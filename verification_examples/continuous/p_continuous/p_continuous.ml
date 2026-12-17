(* The Zelus compiler, version 2.2-dev
  (2026-12-15-15:53) *)
open Ztypes
let r = 30.

let dt = 0.1

let c = 0.05

let kp = 2.

let ki = 0.1

let speed0 = 0.

type ('c , 'b , 'a) _exec =
  { mutable major_34 : 'c ; mutable i_38 : 'b ; mutable speed_36 : 'a }

let exec (cstate_52:Ztypes.cstate) = 
  
  let exec_alloc _ =
    cstate_52.cmax <- (+) cstate_52.cmax  1;
    { major_34 = false ;
      i_38 = (false:bool) ; speed_36 = { pos = 42.; der = 0. } } in
  let exec_step self ((time_33:float) , ()) =
    ((let (cindex_53:int) = cstate_52.cindex in
      let cpos_55 = ref (cindex_53:int) in
      cstate_52.cindex <- (+) cstate_52.cindex  1 ;
      self.major_34 <- cstate_52.major ;
      (if cstate_52.major then
       for i_1 = cindex_53 to 0 do Zls.set cstate_52.dvec  i_1  0. done
       else ((self.speed_36.pos <- Zls.get cstate_52.cvec  !cpos_55 ;
              cpos_55 := (+) !cpos_55  1))) ;
      (let (result_57:float) =
           (if self.i_38 then self.speed_36.pos <- (speed0 : float)) ;
           self.i_38 <- false ;
           (let ((error_35:float): float) = (-.) r  self.speed_36.pos in
            let ((u_37:float): float) = ( *. ) kp  error_35 in
            self.speed_36.der <- (-.) (( *. ) kp  ((-.) r  self.speed_36.pos))
                                       (( *. ) c  self.speed_36.pos) ;
            self.speed_36.pos) in
       cpos_55 := cindex_53 ;
       (if cstate_52.major then
        (((Zls.set cstate_52.cvec  !cpos_55  self.speed_36.pos ;
           cpos_55 := (+) !cpos_55  1)))
        else (((Zls.set cstate_52.dvec  !cpos_55  self.speed_36.der ;
                cpos_55 := (+) !cpos_55  1)))) ; result_57)):float) in 
  let exec_reset self  =
    (self.i_38 <- true:unit) in
  Node { alloc = exec_alloc; step = exec_step ; reset = exec_reset }
type ('f , 'e , 'd , 'c , 'b , 'a) _main =
  { mutable major_40 : 'f ;
    mutable h_51 : 'e ;
    mutable i_49 : 'd ;
    mutable h_47 : 'c ; mutable result_46 : 'b ; mutable speed_44 : 'a }

let main (cstate_58:Ztypes.cstate) = 
  
  let main_alloc _ =
    cstate_58.cmax <- (+) cstate_58.cmax  1;
    { major_40 = false ;
      h_51 = 42. ;
      i_49 = (false:bool) ;
      h_47 = (42.:float) ;
      result_46 = (():unit) ; speed_44 = { pos = 42.; der = 0. } } in
  let main_step self ((time_39:float) , ()) =
    ((let (cindex_59:int) = cstate_58.cindex in
      let cpos_61 = ref (cindex_59:int) in
      cstate_58.cindex <- (+) cstate_58.cindex  1 ;
      self.major_40 <- cstate_58.major ;
      (if cstate_58.major then
       for i_1 = cindex_59 to 0 do Zls.set cstate_58.dvec  i_1  0. done
       else ((self.speed_44.pos <- Zls.get cstate_58.cvec  !cpos_61 ;
              cpos_61 := (+) !cpos_61  1))) ;
      (let (result_63:unit) =
           let h_50 = ref (infinity:float) in
           (if self.i_49 then self.h_47 <- (+.) time_39  0.) ;
           (let (z_48:bool) = (&&) self.major_40  ((>=) time_39  self.h_47) in
            self.h_47 <- (if z_48 then (+.) self.h_47  0.1 else self.h_47) ;
            h_50 := min !h_50  self.h_47 ;
            self.h_51 <- !h_50 ;
            (if self.i_49 then self.speed_44.pos <- (speed0 : float)) ;
            self.i_49 <- false ;
            (let () = () in
             let ((error_43:float): float) = (-.) r  self.speed_44.pos in
             let ((u_45:float): float) = ( *. ) kp  error_43 in
             self.speed_44.der <- (-.) (( *. ) kp 
                                               ((-.) r  self.speed_44.pos)) 
                                       (( *. ) c  self.speed_44.pos) ;
             (let (x_42:float) = self.speed_44.pos in
              let (trigger_41:zero) = z_48 in
              (begin match trigger_41 with
                     | true ->
                         let _ = print_float x_42 in
                         let _ = print_string "," in
                         self.result_46 <- print_newline ()
                     | _ -> self.result_46 <- ()  end) ; self.result_46))) in
       cstate_58.horizon <- min cstate_58.horizon  self.h_51 ;
       cpos_61 := cindex_59 ;
       (if cstate_58.major then
        (((Zls.set cstate_58.cvec  !cpos_61  self.speed_44.pos ;
           cpos_61 := (+) !cpos_61  1)))
        else (((Zls.set cstate_58.dvec  !cpos_61  self.speed_44.der ;
                cpos_61 := (+) !cpos_61  1)))) ; result_63)):unit) in 
  let main_reset self  =
    (self.i_49 <- true:unit) in
  Node { alloc = main_alloc; step = main_step ; reset = main_reset }
