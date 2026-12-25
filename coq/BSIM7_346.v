(* BSIM7_346.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 346) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=439702879694706 ops=94557043 p=11 *)
Lemma bsim_346_00 : halts (TM_from_str "1RB1LD_0RC0RB_1LC0RA_0LE0LB_1LF1RC_0LA0LG_0LD---") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 94557059). vm_cast_no_check (eq_refl (Some true)). Qed.
