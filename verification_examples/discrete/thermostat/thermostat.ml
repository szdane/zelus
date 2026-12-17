(* The Zelus compiler, version 2.2-dev
  (2026-12-15-15:53) *)
open Ztypes
let ca = ( *. ) 5.  (( ** ) 10.  6.)

let res = 0.01

let text = 41.

let r = 68.

let dt = 60.

let kp = 500.

let t0 = 60.8

let error0 = (-.) r  t0

type ('c , 'b , 'a) _exec =
  { mutable i_57 : 'c ; mutable tk1_53 : 'b ; mutable errork1_51 : 'a }

let exec  = 
  
  let exec_alloc _ =
    ();
    { i_57 = (false:bool) ; tk1_53 = (42.:float) ; errork1_51 = (42.:float) } in
  let exec_reset self  =
    (self.i_57 <- true:unit) in 
  let exec_step self () =
    (((if self.i_57 then self.errork1_51 <- error0) ;
      (let (l_55:float) = self.errork1_51 in
       let ((errork_50:float): float) = l_55 in
       let ((uk_54:float): float) = ( *. ) kp  errork_50 in
       (if self.i_57 then self.tk1_53 <- t0) ;
       (let (l_56:float) = self.tk1_53 in
        let ((tk_52:float): float) = l_56 in
        let ((copy_79:float): float) =
            (+.) tk_52 
                 ((/.) (( *. ) ((-.) uk_54 
                                     (( *. ) ((/.) 1.  res) 
                                             ((-.) tk_52  text)))  dt)  
                       ca) in
        self.tk1_53 <- copy_79 ;
        (let ((copy_78:float): float) = (-.) r  self.tk1_53 in
         self.errork1_51 <- copy_78 ;
         self.i_57 <- false ; (tk_52 , uk_54 , errork_50))))):float *
                                                              float * float) in
  Node { alloc = exec_alloc; reset = exec_reset ; step = exec_step }
type ('h , 'g , 'f , 'e , 'd , 'c , 'b , 'a) _main =
  { mutable major_59 : 'h ;
    mutable h_66 : 'g ;
    mutable i_64 : 'f ;
    mutable h_62 : 'e ;
    mutable result_61 : 'd ;
    mutable i_77 : 'c ; mutable tk1_73 : 'b ; mutable errork1_71 : 'a }

let main (cstate_82:Ztypes.cstate) = 
  
  let main_alloc _ =
    ();
    { major_59 = false ;
      h_66 = 42. ;
      i_64 = (false:bool) ;
      h_62 = (42.:float) ;
      result_61 = (():unit) ;
      i_77 = (false:bool) ; tk1_73 = (42.:float) ; errork1_71 = (42.:float) } in
  let main_step self ((time_58:float) , ()) =
    ((self.major_59 <- cstate_82.major ;
      (let (result_87:unit) =
           let h_65 = ref (infinity:float) in
           (if self.i_64 then self.h_62 <- (+.) time_58  0.) ;
           (let (z_63:bool) = (&&) self.major_59  ((>=) time_58  self.h_62) in
            self.h_62 <- (if z_63 then (+.) self.h_62  0.1 else self.h_62) ;
            h_65 := min !h_65  self.h_62 ;
            self.h_66 <- !h_65 ;
            self.i_64 <- false ;
            (let (trigger_60:zero) = z_63 in
             (begin match trigger_60 with
                    | true ->
                        (if self.i_77 then self.errork1_71 <- error0) ;
                        (if self.i_77 then self.tk1_73 <- t0) ;
                        self.i_77 <- false ;
                        (let () = () in
                         let (l_75:float) = self.errork1_71 in
                         let ((errork_70:float): float) = l_75 in
                         let ((uk_74:float): float) = ( *. ) kp  errork_70 in
                         let (l_76:float) = self.tk1_73 in
                         let ((tk_72:float): float) = l_76 in
                         let ((copy_81:float): float) =
                             (+.) tk_72 
                                  ((/.) (( *. ) ((-.) uk_74 
                                                      (( *. ) ((/.) 1.  res) 
                                                              ((-.) tk_72 
                                                                    text))) 
                                                dt)  ca) in
                         self.tk1_73 <- copy_81 ;
                         (let ((copy_80:float): float) = (-.) r  self.tk1_73 in
                          self.errork1_71 <- copy_80 ;
                          (let (errork_67:float) = errork_70 in
                           let (uk_68:float) = uk_74 in
                           let (vk_69:float) = tk_72 in
                           let _ = print_float vk_69 in
                           let _ = print_string "," in
                           let _ = print_float uk_68 in
                           let _ = print_string "," in
                           let _ = print_float errork_67 in
                           self.result_61 <- print_newline ())))
                    | _ -> self.result_61 <- ()  end) ; self.result_61)) in
       cstate_82.horizon <- min cstate_82.horizon  self.h_66 ; result_87)):
    unit) in 
  let main_reset self  =
    ((self.i_64 <- true ; self.i_77 <- true):unit) in
  Node { alloc = main_alloc; step = main_step ; reset = main_reset }
