(* The Zelus compiler, version 2.2-dev
  (2026-11-30-18:37) *)
open Ztypes
type ('h , 'g , 'f , 'e , 'd , 'c , 'b , 'a) _exec =
  { mutable major_62 : 'h ;
    mutable h_75 : 'g ;
    mutable h_73 : 'f ;
    mutable i_71 : 'e ;
    mutable next_70 : 'd ;
    mutable next_69 : 'c ;
    mutable derivative_tuple_64 : 'b ; mutable derivative_tuple_63 : 'a }

let exec (cstate_118:Ztypes.cstate) = 
  
  let exec_alloc _ =
    cstate_118.cmax <- (+) cstate_118.cmax  2 ;
    cstate_118.zmax <- (+) cstate_118.zmax  2;
    { major_62 = false ;
      h_75 = 42. ;
      h_73 = (42.:float) ;
      i_71 = (false:bool) ;
      next_70 = { zin = false; zout = 1. } ;
      next_69 = { zin = false; zout = 1. } ;
      derivative_tuple_64 = { pos = 42.; der = 0. } ;
      derivative_tuple_63 = { pos = 42.; der = 0. } } in
  let exec_step self ((time_61:float) , ()) =
    ((let (cindex_119:int) = cstate_118.cindex in
      let cpos_121 = ref (cindex_119:int) in
      let (zindex_120:int) = cstate_118.zindex in
      let zpos_122 = ref (zindex_120:int) in
      cstate_118.cindex <- (+) cstate_118.cindex  2 ;
      cstate_118.zindex <- (+) cstate_118.zindex  2 ;
      self.major_62 <- cstate_118.major ;
      (if cstate_118.major then
       for i_1 = cindex_119 to 1 do Zls.set cstate_118.dvec  i_1  0. done
       else ((self.derivative_tuple_64.pos <- Zls.get cstate_118.cvec 
                                                      !cpos_121 ;
              cpos_121 := (+) !cpos_121  1) ;
             (self.derivative_tuple_63.pos <- Zls.get cstate_118.cvec 
                                                      !cpos_121 ;
              cpos_121 := (+) !cpos_121  1))) ;
      (let (result_123:float) =
           let h_74 = ref (infinity:float) in
           let encore_72 = ref (false:bool) in
           let (l_67:float) = self.derivative_tuple_63.pos in
           let (l_68:float) = self.derivative_tuple_64.pos in
           (begin match (self.next_69.zin , self.next_70.zin) with
                  | (_ , true) ->
                      let (derivative_tuple_77:float) = l_67 in
                      let ((copy_110:float) , (copy_111:float)) =
                          ((derivative_tuple_77 , (-10.)) : (float  * float)) in
                      self.derivative_tuple_64.pos <- copy_111 ;
                      self.derivative_tuple_63.pos <- copy_110 ;
                      encore_72 := true ;
                      (let (derivative_tuple_76:float) = l_68 in
                       ())
                  | (true , _) ->
                      let (derivative_tuple_79:float) = l_67 in
                      let ((copy_112:float) , (copy_113:float)) =
                          ((derivative_tuple_79 , 10.) : (float  * float)) in
                      self.derivative_tuple_64.pos <- copy_113 ;
                      self.derivative_tuple_63.pos <- copy_112 ;
                      encore_72 := true ;
                      (let (derivative_tuple_78:float) = l_68 in
                       ())
                  | _ -> ()  end) ;
           self.h_73 <- (if !encore_72 then 0. else infinity) ;
           h_74 := min !h_74  self.h_73 ;
           self.h_75 <- !h_74 ;
           (begin match self.i_71 with
                  | true ->
                      let ((derivative_81:float) , (derivative_82:float)) =
                          ((5. , 10.) : (float  * float)) in
                      self.derivative_tuple_63.pos <- derivative_81 ;
                      self.derivative_tuple_64.pos <- derivative_82
                  | false -> ()  end) ;
           self.i_71 <- false ;
           (let (level_66:float) = self.derivative_tuple_63.pos in
            self.next_70.zout <- (-.) level_66  9. ;
            self.next_69.zout <- (-.) 1.  level_66 ;
            (let (flow_65:float) = self.derivative_tuple_64.pos in
             self.derivative_tuple_63.der <- flow_65 ;
             self.derivative_tuple_64.der <- 0. ; level_66)) in
       cstate_118.horizon <- min cstate_118.horizon  self.h_75 ;
       cpos_121 := cindex_119 ;
       (if cstate_118.major then
        (((Zls.set cstate_118.cvec  !cpos_121  self.derivative_tuple_64.pos ;
           cpos_121 := (+) !cpos_121  1) ;
          (Zls.set cstate_118.cvec  !cpos_121  self.derivative_tuple_63.pos ;
           cpos_121 := (+) !cpos_121  1)) ;
         ((self.next_70.zin <- false) ; (self.next_69.zin <- false)))
        else (((self.next_70.zin <- Zls.get_zin cstate_118.zinvec  !zpos_122
                ; zpos_122 := (+) !zpos_122  1) ;
               (self.next_69.zin <- Zls.get_zin cstate_118.zinvec  !zpos_122
                ; zpos_122 := (+) !zpos_122  1)) ;
              zpos_122 := zindex_120 ;
              ((Zls.set cstate_118.zoutvec  !zpos_122  self.next_70.zout ;
                zpos_122 := (+) !zpos_122  1) ;
               (Zls.set cstate_118.zoutvec  !zpos_122  self.next_69.zout ;
                zpos_122 := (+) !zpos_122  1)) ;
              ((Zls.set cstate_118.dvec 
                        !cpos_121  self.derivative_tuple_64.der ;
                cpos_121 := (+) !cpos_121  1) ;
               (Zls.set cstate_118.dvec 
                        !cpos_121  self.derivative_tuple_63.der ;
                cpos_121 := (+) !cpos_121  1)))) ; result_123)):float) in 
  let exec_reset self  =
    (self.i_71 <- true:unit) in
  Node { alloc = exec_alloc; step = exec_step ; reset = exec_reset }
type ('j , 'i , 'h , 'g , 'f , 'e , 'd , 'c , 'b , 'a) _main =
  { mutable major_84 : 'j ;
    mutable h_102 : 'i ;
    mutable h_100 : 'h ;
    mutable i_98 : 'g ;
    mutable next_97 : 'f ;
    mutable next_96 : 'e ;
    mutable h_94 : 'd ;
    mutable result_91 : 'c ;
    mutable derivative_tuple_88 : 'b ; mutable derivative_tuple_87 : 'a }

let main (cstate_124:Ztypes.cstate) = 
  
  let main_alloc _ =
    cstate_124.cmax <- (+) cstate_124.cmax  2 ;
    cstate_124.zmax <- (+) cstate_124.zmax  2;
    { major_84 = false ;
      h_102 = 42. ;
      h_100 = (42.:float) ;
      i_98 = (false:bool) ;
      next_97 = { zin = false; zout = 1. } ;
      next_96 = { zin = false; zout = 1. } ;
      h_94 = (42.:float) ;
      result_91 = (():unit) ;
      derivative_tuple_88 = { pos = 42.; der = 0. } ;
      derivative_tuple_87 = { pos = 42.; der = 0. } } in
  let main_step self ((time_83:float) , ()) =
    ((let (cindex_125:int) = cstate_124.cindex in
      let cpos_127 = ref (cindex_125:int) in
      let (zindex_126:int) = cstate_124.zindex in
      let zpos_128 = ref (zindex_126:int) in
      cstate_124.cindex <- (+) cstate_124.cindex  2 ;
      cstate_124.zindex <- (+) cstate_124.zindex  2 ;
      self.major_84 <- cstate_124.major ;
      (if cstate_124.major then
       for i_1 = cindex_125 to 1 do Zls.set cstate_124.dvec  i_1  0. done
       else ((self.derivative_tuple_88.pos <- Zls.get cstate_124.cvec 
                                                      !cpos_127 ;
              cpos_127 := (+) !cpos_127  1) ;
             (self.derivative_tuple_87.pos <- Zls.get cstate_124.cvec 
                                                      !cpos_127 ;
              cpos_127 := (+) !cpos_127  1))) ;
      (let (result_129:unit) =
           let h_101 = ref (infinity:float) in
           let encore_99 = ref (false:bool) in
           let (l_92:float) = self.derivative_tuple_87.pos in
           let (l_93:float) = self.derivative_tuple_88.pos in
           (begin match (self.next_96.zin , self.next_97.zin) with
                  | (_ , true) ->
                      let (derivative_tuple_104:float) = l_92 in
                      let ((copy_114:float) , (copy_115:float)) =
                          ((derivative_tuple_104 , (-10.)) : (float  * float)) in
                      self.derivative_tuple_88.pos <- copy_115 ;
                      self.derivative_tuple_87.pos <- copy_114 ;
                      encore_99 := true ;
                      (let (derivative_tuple_103:float) = l_93 in
                       ())
                  | (true , _) ->
                      let (derivative_tuple_106:float) = l_92 in
                      let ((copy_116:float) , (copy_117:float)) =
                          ((derivative_tuple_106 , 10.) : (float  * float)) in
                      self.derivative_tuple_88.pos <- copy_117 ;
                      self.derivative_tuple_87.pos <- copy_116 ;
                      encore_99 := true ;
                      (let (derivative_tuple_105:float) = l_93 in
                       ())
                  | _ -> ()  end) ;
           self.h_100 <- (if !encore_99 then 0. else infinity) ;
           (if self.i_98 then self.h_94 <- (+.) time_83  0.) ;
           (let (z_95:bool) = (&&) self.major_84  ((>=) time_83  self.h_94) in
            self.h_94 <- (if z_95 then (+.) self.h_94  0.1 else self.h_94) ;
            h_101 := min !h_101  (min self.h_100  self.h_94) ;
            self.h_102 <- !h_101 ;
            (begin match self.i_98 with
                   | true ->
                       let ((derivative_108:float) , (derivative_109:float)) =
                           ((5. , 10.) : (float  * float)) in
                       self.derivative_tuple_87.pos <- derivative_108 ;
                       self.derivative_tuple_88.pos <- derivative_109
                   | false -> ()  end) ;
            self.i_98 <- false ;
            (let () = () in
             let (level_90:float) = self.derivative_tuple_87.pos in
             self.next_97.zout <- (-.) level_90  9. ;
             self.next_96.zout <- (-.) 1.  level_90 ;
             (let (flow_89:float) = self.derivative_tuple_88.pos in
              self.derivative_tuple_87.der <- flow_89 ;
              self.derivative_tuple_88.der <- 0. ;
              (let (level_85:float) = level_90 in
               let (trigger_86:zero) = z_95 in
               (begin match trigger_86 with
                      | true ->
                          let _ = print_float level_85 in
                          self.result_91 <- print_newline ()
                      | _ -> self.result_91 <- ()  end) ; self.result_91)))) in
       cstate_124.horizon <- min cstate_124.horizon  self.h_102 ;
       cpos_127 := cindex_125 ;
       (if cstate_124.major then
        (((Zls.set cstate_124.cvec  !cpos_127  self.derivative_tuple_88.pos ;
           cpos_127 := (+) !cpos_127  1) ;
          (Zls.set cstate_124.cvec  !cpos_127  self.derivative_tuple_87.pos ;
           cpos_127 := (+) !cpos_127  1)) ;
         ((self.next_97.zin <- false) ; (self.next_96.zin <- false)))
        else (((self.next_97.zin <- Zls.get_zin cstate_124.zinvec  !zpos_128
                ; zpos_128 := (+) !zpos_128  1) ;
               (self.next_96.zin <- Zls.get_zin cstate_124.zinvec  !zpos_128
                ; zpos_128 := (+) !zpos_128  1)) ;
              zpos_128 := zindex_126 ;
              ((Zls.set cstate_124.zoutvec  !zpos_128  self.next_97.zout ;
                zpos_128 := (+) !zpos_128  1) ;
               (Zls.set cstate_124.zoutvec  !zpos_128  self.next_96.zout ;
                zpos_128 := (+) !zpos_128  1)) ;
              ((Zls.set cstate_124.dvec 
                        !cpos_127  self.derivative_tuple_88.der ;
                cpos_127 := (+) !cpos_127  1) ;
               (Zls.set cstate_124.dvec 
                        !cpos_127  self.derivative_tuple_87.der ;
                cpos_127 := (+) !cpos_127  1)))) ; result_129)):unit) in 
  let main_reset self  =
    (self.i_98 <- true:unit) in
  Node { alloc = main_alloc; step = main_step ; reset = main_reset }
