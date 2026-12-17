(* The Zelus compiler, version 2.2-dev
  (2026-11-19-21:13) *)
open Ztypes
let r = 1.

let dt = 0.1

let kp = (/.) (( *. ) 0.2  1.)  dt

let x0 = 0.

let error0 = (-.) r  x0

let kmin = 5.

let eps = ( *. ) (( ** ) ((-.) 1.  (( *. ) kp  dt))  kmin)  error0

type ('b , 'a) _exec =
  { mutable i_51 : 'b ; mutable xk1_49 : 'a }

let exec  = 
   let exec_alloc _ =
     ();{ i_51 = (false:bool) ; xk1_49 = (42.:float) } in
  let exec_reset self  =
    (self.i_51 <- true:unit) in 
  let exec_step self () =
    (((if self.i_51 then self.xk1_49 <- x0) ;
      (let (l_50:float) = self.xk1_49 in
       let ((xk_48:float): float) = l_50 in
       let ((errork_45:float): float) = (-.) r  xk_48 in
       let ((uk_47:float): float) = ( *. ) kp  errork_45 in
       let ((copy_70:float): float) = (+.) xk_48  (( *. ) uk_47  dt) in
       self.xk1_49 <- copy_70 ;
       self.i_51 <- false ;
       (let ((errorkmin_46:float): float) =
            ( *. ) (( ** ) ((-.) 1.  (( *. ) kp  dt))  kmin)  errork_45 in
        (xk_48 , errork_45)))):float * float) in
  Node { alloc = exec_alloc; reset = exec_reset ; step = exec_step }
type ('g , 'f , 'e , 'd , 'c , 'b , 'a) _main =
  { mutable major_53 : 'g ;
    mutable h_60 : 'f ;
    mutable i_58 : 'e ;
    mutable h_56 : 'd ;
    mutable result_55 : 'c ; mutable i_69 : 'b ; mutable xk1_67 : 'a }

let main (cstate_72:Ztypes.cstate) = 
  
  let main_alloc _ =
    ();
    { major_53 = false ;
      h_60 = 42. ;
      i_58 = (false:bool) ;
      h_56 = (42.:float) ;
      result_55 = (():unit) ; i_69 = (false:bool) ; xk1_67 = (42.:float) } in
  let main_step self ((time_52:float) , ()) =
    ((self.major_53 <- cstate_72.major ;
      (let (result_77:unit) =
           let h_59 = ref (infinity:float) in
           (if self.i_58 then self.h_56 <- (+.) time_52  0.) ;
           (let (z_57:bool) = (&&) self.major_53  ((>=) time_52  self.h_56) in
            self.h_56 <- (if z_57 then (+.) self.h_56  0.1 else self.h_56) ;
            h_59 := min !h_59  self.h_56 ;
            self.h_60 <- !h_59 ;
            self.i_58 <- false ;
            (let (trigger_54:zero) = z_57 in
             (begin match trigger_54 with
                    | true ->
                        (if self.i_69 then self.xk1_67 <- x0) ;
                        self.i_69 <- false ;
                        (let () = () in
                         let (l_68:float) = self.xk1_67 in
                         let ((xk_66:float): float) = l_68 in
                         let ((errork_63:float): float) = (-.) r  xk_66 in
                         let ((uk_65:float): float) = ( *. ) kp  errork_63 in
                         let ((copy_71:float): float) =
                             (+.) xk_66  (( *. ) uk_65  dt) in
                         self.xk1_67 <- copy_71 ;
                         (let ((errorkmin_64:float): float) =
                              ( *. ) (( ** ) ((-.) 1.  (( *. ) kp  dt))  kmin)
                                      errork_63 in
                          let (errork_61:float) = errork_63 in
                          let (xk_62:float) = xk_66 in
                          let _ = print_float xk_62 in
                          let _ = print_string "," in
                          let _ = print_float errork_61 in
                          let _ = print_string "," in
                          let _ = print_float eps in
                          let _ = print_string "," in
                          let _ = print_float kmin in
                          let _ = print_string "," in
                          let _ = print_float r in
                          self.result_55 <- print_newline ()))
                    | _ -> self.result_55 <- ()  end) ; self.result_55)) in
       cstate_72.horizon <- min cstate_72.horizon  self.h_60 ; result_77)):
    unit) in 
  let main_reset self  =
    ((self.i_58 <- true ; self.i_69 <- true):unit) in
  Node { alloc = main_alloc; step = main_step ; reset = main_reset }
