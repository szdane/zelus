(* The Zelus compiler, version 2.2-dev
  (2026-12-15-15:53) *)
open Ztypes
let r = 1.

let mass = 3.

let k = 10.

let b = 4.

let kp = 30.

let ki = 0.

let dt = 0.1

type ('d , 'c , 'b , 'a) _exec =
  { mutable xk1_79 : 'd ;
    mutable speedk1_76 : 'c ;
    mutable integralk1_74 : 'b ; mutable errork1_72 : 'a }

let exec  = 
  
  let exec_alloc _ =
    ();
    { xk1_79 = (42.:float) ;
      speedk1_76 = (42.:float) ;
      integralk1_74 = (42.:float) ; errork1_72 = (42.:float) } in
  let exec_reset self  =
    ((self.integralk1_74 <- 0. ;
      self.errork1_72 <- 1. ; self.speedk1_76 <- 0. ; self.xk1_79 <- 0.):
    unit) in 
  let exec_step self () =
    ((let (l_81:float) = self.integralk1_74 in
      let ((integralk_73:float): float) = l_81 in
      let (l_80:float) = self.errork1_72 in
      let ((errork_71:float): float) = l_80 in
      let ((uk_77:float): float) =
          (+.) (( *. ) kp  errork_71)  (( *. ) ki  integralk_73) in
      let (l_82:float) = self.speedk1_76 in
      let ((speedk_75:float): float) = l_82 in
      let (l_83:float) = self.xk1_79 in
      let ((xk_78:float): float) = l_83 in
      let ((copy_112:float): float) =
          (+.) speedk_75 
               ((/.) (( *. ) ((+.) ((-.) (( *. ) ((~-.) k)  xk_78) 
                                         (( *. ) b  speedk_75))  uk_77)  
                             dt)  mass) in
      self.speedk1_76 <- copy_112 ;
      (let ((copy_113:float): float) = (+.) xk_78  (( *. ) speedk_75  dt) in
       self.xk1_79 <- copy_113 ;
       (let ((copy_111:float): float) = (-.) r  self.xk1_79 in
        self.errork1_72 <- copy_111 ;
        (let ((copy_110:float): float) =
             (+.) integralk_73  (( *. ) self.errork1_72  dt) in
         self.integralk1_74 <- copy_110 ;
         (xk_78 , uk_77 , errork_71 , integralk_73))))):float *
                                                        float * float * float) in
  Node { alloc = exec_alloc; reset = exec_reset ; step = exec_step }
type ('i , 'h , 'g , 'f , 'e , 'd , 'c , 'b , 'a) _main =
  { mutable major_85 : 'i ;
    mutable h_92 : 'h ;
    mutable i_90 : 'g ;
    mutable h_88 : 'f ;
    mutable result_87 : 'e ;
    mutable xk1_105 : 'd ;
    mutable speedk1_102 : 'c ;
    mutable integralk1_100 : 'b ; mutable errork1_98 : 'a }

let main (cstate_118:Ztypes.cstate) = 
  
  let main_alloc _ =
    ();
    { major_85 = false ;
      h_92 = 42. ;
      i_90 = (false:bool) ;
      h_88 = (42.:float) ;
      result_87 = (():unit) ;
      xk1_105 = (42.:float) ;
      speedk1_102 = (42.:float) ;
      integralk1_100 = (42.:float) ; errork1_98 = (42.:float) } in
  let main_step self ((time_84:float) , ()) =
    ((self.major_85 <- cstate_118.major ;
      (let (result_123:unit) =
           let h_91 = ref (infinity:float) in
           (if self.i_90 then self.h_88 <- (+.) time_84  0.) ;
           (let (z_89:bool) = (&&) self.major_85  ((>=) time_84  self.h_88) in
            self.h_88 <- (if z_89 then (+.) self.h_88  0.1 else self.h_88) ;
            h_91 := min !h_91  self.h_88 ;
            self.h_92 <- !h_91 ;
            self.i_90 <- false ;
            (let (trigger_86:zero) = z_89 in
             (begin match trigger_86 with
                    | true ->
                        let () = () in
                        let (l_107:float) = self.integralk1_100 in
                        let ((integralk_99:float): float) = l_107 in
                        let (l_106:float) = self.errork1_98 in
                        let ((errork_97:float): float) = l_106 in
                        let ((uk_103:float): float) =
                            (+.) (( *. ) kp  errork_97) 
                                 (( *. ) ki  integralk_99) in
                        let (l_108:float) = self.speedk1_102 in
                        let ((speedk_101:float): float) = l_108 in
                        let (l_109:float) = self.xk1_105 in
                        let ((xk_104:float): float) = l_109 in
                        let ((copy_116:float): float) =
                            (+.) speedk_101 
                                 ((/.) (( *. ) ((+.) ((-.) (( *. ) ((~-.) k) 
                                                                   xk_104) 
                                                           (( *. ) b 
                                                                   speedk_101))
                                                      uk_103)  dt)  mass) in
                        self.speedk1_102 <- copy_116 ;
                        (let ((copy_117:float): float) =
                             (+.) xk_104  (( *. ) speedk_101  dt) in
                         self.xk1_105 <- copy_117 ;
                         (let ((copy_115:float): float) =
                              (-.) r  self.xk1_105 in
                          self.errork1_98 <- copy_115 ;
                          (let ((copy_114:float): float) =
                               (+.) integralk_99 
                                    (( *. ) self.errork1_98  dt) in
                           self.integralk1_100 <- copy_114 ;
                           (let (derivativek_93:float) = integralk_99 in
                            let (errork_94:float) = errork_97 in
                            let (uk_95:float) = uk_103 in
                            let (xk_96:float) = xk_104 in
                            let _ = print_float xk_96 in
                            let _ = print_string "," in
                            let _ = print_float uk_95 in
                            let _ = print_string "," in
                            let _ = print_float errork_94 in
                            let _ = print_string "," in
                            let _ = print_float derivativek_93 in
                            self.result_87 <- print_newline ()))))
                    | _ -> self.result_87 <- ()  end) ; self.result_87)) in
       cstate_118.horizon <- min cstate_118.horizon  self.h_92 ; result_123)):
    unit) in 
  let main_reset self  =
    ((self.i_90 <- true ;
      self.integralk1_100 <- 0. ;
      self.errork1_98 <- 1. ; self.speedk1_102 <- 0. ; self.xk1_105 <- 0.):
    unit) in
  Node { alloc = main_alloc; step = main_step ; reset = main_reset }
