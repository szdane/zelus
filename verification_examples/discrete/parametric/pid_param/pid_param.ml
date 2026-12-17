(* The Zelus compiler, version 2.2-dev
  (2026-12-15-15:53) *)
open Ztypes
let r = 1.

let dt = 0.1

let kp = 2.

let ki = 1.

let kd = 0.5

let calc_energyk1v2 (((energyk1_388:float): float) ,
                     ((alpha_383:float): float) ,
                     ((beta_384:float): float) ,
                     ((gamma_392:float): float) ,
                     ((mu_396:float): float) ,
                     ((errork1dev_391:float): float) ,
                     ((integralk1dev_395:float): float) ,
                     ((derivativek1dev_387:float): float) ,
                     ((errork1_390:float): float) ,
                     ((integralk1_394:float): float) ,
                     ((derivativek1_386:float): float) ,
                     ((errork_389:float): float) ,
                     ((integralk_393:float): float) ,
                     ((derivativek_385:float): float)) =
  let ((energyk1v2_397:float): float) = energyk1_388 in
  energyk1v2_397

let calc_energyk1v2p1 (((energyk1v2p1_400:float): float) ,
                       ((alpha_398:float): float) ,
                       ((errork1dev_402:float): float) ,
                       ((errork_401:float): float) ,
                       ((integralk_403:float): float) ,
                       ((derivativek_399:float): float)) =
  let ((energyk1v2p1v2_404:float): float) = energyk1v2p1_400 in
  let ((energyk1v2p1v3_405:float): float) = energyk1v2p1v2_404 in
  let ((energyk1v2p1vf_406:float): float) = energyk1v2p1v3_405 in
  let ((energyk1v2p1vf2_407:float): float) = energyk1v2p1vf_406 in
  energyk1v2p1vf2_407

let calc_energyk1v2p2 (((energyk1v2p2_410:float): float) ,
                       ((beta_408:float): float) ,
                       ((gamma_413:float): float) ,
                       ((errork1dev_412:float): float) ,
                       ((integralk1dev_415:float): float) ,
                       ((errork_411:float): float) ,
                       ((integralk_414:float): float) ,
                       ((derivativek_409:float): float)) =
  let ((energyk1v2p2v2_416:float): float) = energyk1v2p2_410 in
  let ((energyk1v2p2vf_417:float): float) = energyk1v2p2v2_416 in
  energyk1v2p2v2_416

let calc_energyk1v2p3 (((energyk1v2p3_420:float): float) ,
                       ((mu_423:float): float) ,
                       ((derivativek1dev_419:float): float) ,
                       ((errork_421:float): float) ,
                       ((integralk_422:float): float) ,
                       ((derivativek_418:float): float)) =
  let ((energyk1v2p3v2_424:float): float) =
      ( *. ) (( *. ) ((-.) 1.  (( *. ) kp  dt))  dt) 
             (( ** ) derivativek1dev_419  2.) in
  let ((energyk1v2p3v3_425:float): float) = energyk1v2p3v2_424 in
  let ((energyk1v2p3vf_426:float): float) = energyk1v2p3v3_425 in
  energyk1v2p3vf_426

let calc_energyk1vf (((energyk1_432:float): float) ,
                     ((alpha_427:float): float) ,
                     ((beta_428:float): float) ,
                     ((gamma_436:float): float) ,
                     ((mu_440:float): float) ,
                     ((errork1dev_435:float): float) ,
                     ((integralk1dev_439:float): float) ,
                     ((derivativek1dev_431:float): float) ,
                     ((errork1_434:float): float) ,
                     ((integralk1_438:float): float) ,
                     ((derivativek1_430:float): float) ,
                     ((errork_433:float): float) ,
                     ((integralk_437:float): float) ,
                     ((derivativek_429:float): float)) =
  let ((energyk1v2_441:float): float) =
      calc_energyk1v2 (energyk1_432 ,
                       alpha_427 ,
                       beta_428 ,
                       gamma_436 ,
                       mu_440 ,
                       errork1dev_435 ,
                       integralk1dev_439 ,
                       derivativek1dev_431 ,
                       errork1_434 ,
                       integralk1_438 ,
                       derivativek1_430 ,
                       errork_433 , integralk_437 , derivativek_429) in
  let ((energyk1v2p1_442:float): float) =
      ( *. ) alpha_427  (( ** ) errork1dev_435  2.) in
  let ((energyk1v2p1vf_443:float): float) =
      calc_energyk1v2p1 (energyk1v2p1_442 ,
                         alpha_427 ,
                         errork1dev_435 ,
                         errork_433 , integralk_437 , derivativek_429) in
  let ((energyk1v2p2_444:float): float) =
      ( *. ) beta_428 
             (( ** ) ((+.) (( *. ) gamma_436  errork1dev_435) 
                           integralk1dev_439)  2.) in
  let ((energyk1v2p2vf_445:float): float) =
      calc_energyk1v2p2 (energyk1v2p2_444 ,
                         beta_428 ,
                         gamma_436 ,
                         errork1dev_435 ,
                         integralk1dev_439 ,
                         errork_433 , integralk_437 , derivativek_429) in
  let ((energyk1v2p3_446:float): float) =
      ( *. ) mu_440  (( ** ) derivativek1dev_431  2.) in
  let ((energyk1v2p3vf_447:float): float) =
      calc_energyk1v2p3 (energyk1v2p3_446 ,
                         mu_440 ,
                         derivativek1dev_431 ,
                         errork_433 , integralk_437 , derivativek_429) in
  let ((energyk1v3_448:float): float) =
      (+.) ((+.) energyk1v2p1vf_443  energyk1v2p2vf_445)  energyk1v2p3vf_447 in
  let ((energyk1vf_449:float): float) = energyk1_432 in
  energyk1vf_449

let calc_energykvf (((energykv2_452:float): float) ,
                    ((energyk_451:float): float) ,
                    ((errork_453:float): float) ,
                    ((integralk_454:float): float) ,
                    ((derivativek_450:float): float)) =
  let ((energykvf_455:float): float) = energykv2_452 in
  energykvf_455

let calc_diffenergy (((energyk1vf_459:float): float) ,
                     ((energykv2_460:float): float) ,
                     ((energyk1_458:float): float) ,
                     ((energyk_457:float): float) ,
                     ((errork_461:float): float) ,
                     ((integralk_462:float): float) ,
                     ((derivativek_456:float): float)) =
  let ((energykvf_465:float): float) =
      calc_energykvf (energykv2_460 ,
                      energyk_457 ,
                      errork_461 , integralk_462 , derivativek_456) in
  let ((diffenergyv1_463:float): float) = (-.) energyk1vf_459  energykv2_460 in
  let ((diffenergyvf_464:float): float) = diffenergyv1_463 in
  diffenergyvf_464

type ('f , 'e , 'd , 'c , 'b , 'a) _exec =
  { mutable i_494 : 'f ;
    mutable xk1_487 : 'e ;
    mutable integralk1_482 : 'd ;
    mutable errork1_478 : 'c ;
    mutable energyk1bound_474 : 'b ; mutable derivativek1_469 : 'a }

let exec  = 
  
  let exec_alloc _ =
    ();
    { i_494 = (false:bool) ;
      xk1_487 = (42.:float) ;
      integralk1_482 = (42.:float) ;
      errork1_478 = (42.:float) ;
      energyk1bound_474 = (42.:float) ; derivativek1_469 = (42.:float) } in
  let exec_reset self  =
    ((self.derivativek1_469 <- 0. ;
      self.integralk1_482 <- 0. ;
      self.errork1_478 <- 1. ; self.xk1_487 <- 0. ; self.i_494 <- true):
    unit) in 
  let exec_step self () =
    ((let (l_489:float) = self.derivativek1_469 in
      let ((derivativek_468:float): float) = l_489 in
      let (l_492:float) = self.integralk1_482 in
      let ((integralk_481:float): float) = l_492 in
      let (l_491:float) = self.errork1_478 in
      let ((errork_477:float): float) = l_491 in
      let ((uk_485:float): float) =
          (-.) ((+.) (( *. ) kp  errork_477)  (( *. ) ki  integralk_481)) 
               (( *. ) kd  derivativek_468) in
      let (l_493:float) = self.xk1_487 in
      let ((xk_486:float): float) = l_493 in
      let ((copy_542:float): float) = (+.) xk_486  (( *. ) uk_485  dt) in
      self.xk1_487 <- copy_542 ;
      (let ((copy_541:float): float) = (-.) r  self.xk1_487 in
       self.errork1_478 <- copy_541 ;
       (let ((copy_540:float): float) =
            (+.) integralk_481  (( *. ) self.errork1_478  dt) in
        self.integralk1_482 <- copy_540 ;
        (let ((copy_539:float): float) =
             (/.) ((-.) self.errork1_478  errork_477)  dt in
         self.derivativek1_469 <- copy_539 ;
         (let ((mu_484:float): float) = ( *. ) ((-.) 1.  (( *. ) kp  dt))  dt in
          let ((gamma_480:float): float) = (-.) ((/.) 1.  kp)  dt in
          let ((beta_467:float): float) = ( *. ) kp  ki in
          let ((alpha_466:float): float) =
              (/.) ((-.) (( ** ) kp  2.)  ki)  kp in
          let ((energyk1_473:float): float) =
              (+.) ((+.) (( *. ) alpha_466  (( ** ) self.errork1_478  2.)) 
                         (( *. ) beta_467 
                                 (( ** ) ((+.) (( *. ) gamma_480 
                                                       self.errork1_478) 
                                               self.integralk1_482)  
                                         2.))) 
                   (( *. ) mu_484  (( ** ) self.derivativek1_469  2.)) in
          let ((copy_538:float): float) = energyk1_473 in
          (if self.i_494 then
           self.energyk1bound_474 <- (+.) alpha_466 
                                          (( *. ) beta_467 
                                                  (( ** ) gamma_480  2.))) ;
          (let (l_490:float) = self.energyk1bound_474 in
           self.energyk1bound_474 <- copy_538 ;
           self.i_494 <- false ;
           (let ((xkbound_488:float): float) = xk_486 in
            let ((derivativek1dev_470:float): float) =
                (+.) ((-.) ((-.) 0.  (( *. ) kp  errork_477)) 
                           (( *. ) ki  integralk_481)) 
                     (( *. ) kd  derivativek_468) in
            let ((integralk1dev_483:float): float) =
                (+.) ((+.) (( *. ) (( *. ) dt  ((-.) 1.  (( *. ) kp  dt))) 
                                   errork_477) 
                           (( *. ) ((-.) 1.  (( *. ) ki  (( ** ) dt  2.))) 
                                   integralk_481)) 
                     (( *. ) (( *. ) kd  (( ** ) dt  2.))  derivativek_468) in
            let ((errork1dev_479:float): float) =
                (+.) ((-.) (( *. ) ((-.) 1.  (( *. ) kp  dt))  errork_477) 
                           (( *. ) (( *. ) ki  dt)  integralk_481)) 
                     (( *. ) (( *. ) kd  dt)  derivativek_468) in
            let ((energyk1vf_475:float): float) =
                calc_energyk1vf (energyk1_473 ,
                                 alpha_466 ,
                                 beta_467 ,
                                 gamma_480 ,
                                 mu_484 ,
                                 errork1dev_479 ,
                                 integralk1dev_483 ,
                                 derivativek1dev_470 ,
                                 self.errork1_478 ,
                                 self.integralk1_482 ,
                                 self.derivativek1_469 ,
                                 errork_477 , integralk_481 , derivativek_468) in
            let ((energyk_472:float): float) = l_490 in
            let ((energykv2_476:float): float) = energyk_472 in
            let ((diffenergy_471:float): float) =
                calc_diffenergy (energyk1vf_475 ,
                                 energykv2_476 ,
                                 energyk1_473 ,
                                 energyk_472 ,
                                 errork_477 , integralk_481 , derivativek_468) in
            (xk_486 , uk_485 , errork_477 , integralk_481 , derivativek_468)))))))):
    float * float * float * float * float) in
  Node { alloc = exec_alloc; reset = exec_reset ; step = exec_step }
type ('k , 'j , 'i , 'h , 'g , 'f , 'e , 'd , 'c , 'b , 'a) _main =
  { mutable major_496 : 'k ;
    mutable h_503 : 'j ;
    mutable i_501 : 'i ;
    mutable h_499 : 'h ;
    mutable result_498 : 'g ;
    mutable i_537 : 'f ;
    mutable xk1_530 : 'e ;
    mutable integralk1_525 : 'd ;
    mutable errork1_521 : 'c ;
    mutable energyk1bound_517 : 'b ; mutable derivativek1_512 : 'a }

let main (cstate_548:Ztypes.cstate) = 
  
  let main_alloc _ =
    ();
    { major_496 = false ;
      h_503 = 42. ;
      i_501 = (false:bool) ;
      h_499 = (42.:float) ;
      result_498 = (():unit) ;
      i_537 = (false:bool) ;
      xk1_530 = (42.:float) ;
      integralk1_525 = (42.:float) ;
      errork1_521 = (42.:float) ;
      energyk1bound_517 = (42.:float) ; derivativek1_512 = (42.:float) } in
  let main_step self ((time_495:float) , ()) =
    ((self.major_496 <- cstate_548.major ;
      (let (result_553:unit) =
           let h_502 = ref (infinity:float) in
           (if self.i_501 then self.h_499 <- (+.) time_495  0.) ;
           (let (z_500:bool) =
                (&&) self.major_496  ((>=) time_495  self.h_499) in
            self.h_499 <- (if z_500 then (+.) self.h_499  0.1 else self.h_499)
            ;
            h_502 := min !h_502  self.h_499 ;
            self.h_503 <- !h_502 ;
            self.i_501 <- false ;
            (let (trigger_497:zero) = z_500 in
             (begin match trigger_497 with
                    | true ->
                        let ((gamma_523:float): float) =
                            (-.) ((/.) 1.  kp)  dt in
                        let ((beta_510:float): float) = ( *. ) kp  ki in
                        let ((alpha_509:float): float) =
                            (/.) ((-.) (( ** ) kp  2.)  ki)  kp in
                        (if self.i_537 then
                         self.energyk1bound_517 <- (+.) alpha_509 
                                                        (( *. ) beta_510 
                                                                (( ** ) 
                                                                   gamma_523 
                                                                   2.))) ;
                        self.i_537 <- false ;
                        (let () = () in
                         let (l_532:float) = self.derivativek1_512 in
                         let ((derivativek_511:float): float) = l_532 in
                         let (l_535:float) = self.integralk1_525 in
                         let ((integralk_524:float): float) = l_535 in
                         let (l_534:float) = self.errork1_521 in
                         let ((errork_520:float): float) = l_534 in
                         let ((uk_528:float): float) =
                             (-.) ((+.) (( *. ) kp  errork_520) 
                                        (( *. ) ki  integralk_524)) 
                                  (( *. ) kd  derivativek_511) in
                         let (l_536:float) = self.xk1_530 in
                         let ((xk_529:float): float) = l_536 in
                         let ((copy_547:float): float) =
                             (+.) xk_529  (( *. ) uk_528  dt) in
                         self.xk1_530 <- copy_547 ;
                         (let ((copy_546:float): float) =
                              (-.) r  self.xk1_530 in
                          self.errork1_521 <- copy_546 ;
                          (let ((copy_545:float): float) =
                               (+.) integralk_524 
                                    (( *. ) self.errork1_521  dt) in
                           self.integralk1_525 <- copy_545 ;
                           (let ((copy_544:float): float) =
                                (/.) ((-.) self.errork1_521  errork_520)  dt in
                            self.derivativek1_512 <- copy_544 ;
                            (let ((mu_527:float): float) =
                                 ( *. ) ((-.) 1.  (( *. ) kp  dt))  dt in
                             let ((energyk1_516:float): float) =
                                 (+.) ((+.) (( *. ) alpha_509 
                                                    (( ** ) self.errork1_521 
                                                            2.)) 
                                            (( *. ) beta_510 
                                                    (( ** ) ((+.) (( *. ) 
                                                                    gamma_523
                                                                    
                                                                    self.errork1_521)
                                                                  
                                                                  self.integralk1_525)
                                                             2.))) 
                                      (( *. ) mu_527 
                                              (( ** ) self.derivativek1_512 
                                                      2.)) in
                             let ((copy_543:float): float) = energyk1_516 in
                             let (l_533:float) = self.energyk1bound_517 in
                             self.energyk1bound_517 <- copy_543 ;
                             (let ((xkbound_531:float): float) = xk_529 in
                              let ((derivativek1dev_513:float): float) =
                                  (+.) ((-.) ((-.) 0. 
                                                   (( *. ) kp  errork_520)) 
                                             (( *. ) ki  integralk_524)) 
                                       (( *. ) kd  derivativek_511) in
                              let ((integralk1dev_526:float): float) =
                                  (+.) ((+.) (( *. ) (( *. ) dt 
                                                             ((-.) 1. 
                                                                   (( *. ) 
                                                                    kp  dt)))
                                                      errork_520) 
                                             (( *. ) ((-.) 1. 
                                                           (( *. ) ki 
                                                                   (( ** ) 
                                                                    dt  2.)))
                                                      integralk_524)) 
                                       (( *. ) (( *. ) kd  (( ** ) dt  2.)) 
                                               derivativek_511) in
                              let ((errork1dev_522:float): float) =
                                  (+.) ((-.) (( *. ) ((-.) 1. 
                                                           (( *. ) kp  dt)) 
                                                     errork_520) 
                                             (( *. ) (( *. ) ki  dt) 
                                                     integralk_524)) 
                                       (( *. ) (( *. ) kd  dt) 
                                               derivativek_511) in
                              let ((energyk1vf_518:float): float) =
                                  calc_energyk1vf (energyk1_516 ,
                                                   alpha_509 ,
                                                   beta_510 ,
                                                   gamma_523 ,
                                                   mu_527 ,
                                                   errork1dev_522 ,
                                                   integralk1dev_526 ,
                                                   derivativek1dev_513 ,
                                                   self.errork1_521 ,
                                                   self.integralk1_525 ,
                                                   self.derivativek1_512 ,
                                                   errork_520 ,
                                                   integralk_524 ,
                                                   derivativek_511) in
                              let ((energyk_515:float): float) = l_533 in
                              let ((energykv2_519:float): float) =
                                  energyk_515 in
                              let ((diffenergy_514:float): float) =
                                  calc_diffenergy (energyk1vf_518 ,
                                                   energykv2_519 ,
                                                   energyk1_516 ,
                                                   energyk_515 ,
                                                   errork_520 ,
                                                   integralk_524 ,
                                                   derivativek_511) in
                              let (derivativek_504:float) = derivativek_511 in
                              let (integralk_506:float) = integralk_524 in
                              let (errork_505:float) = errork_520 in
                              let (uk_507:float) = uk_528 in
                              let (xk_508:float) = xk_529 in
                              let _ = print_float xk_508 in
                              let _ = print_string "," in
                              let _ = print_float uk_507 in
                              let _ = print_string "," in
                              let _ = print_float errork_505 in
                              let _ = print_string "," in
                              let _ = print_float integralk_506 in
                              let _ = print_string "," in
                              let _ = print_float derivativek_504 in
                              self.result_498 <- print_newline ()))))))
                    | _ -> self.result_498 <- ()  end) ; self.result_498)) in
       cstate_548.horizon <- min cstate_548.horizon  self.h_503 ; result_553)):
    unit) in 
  let main_reset self  =
    ((self.i_501 <- true ;
      self.i_537 <- true ;
      self.derivativek1_512 <- 0. ;
      self.integralk1_525 <- 0. ; self.errork1_521 <- 1. ; self.xk1_530 <- 0.):
    unit) in
  Node { alloc = main_alloc; step = main_step ; reset = main_reset }
