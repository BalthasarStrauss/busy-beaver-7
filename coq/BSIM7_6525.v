(* BSIM7_6525.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6525) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51907587996749 ops=25098502 p=4 *)
Lemma bsim_6525_00 : halts (TM_from_str "1RB1LF_1RC0LA_1RD0LF_1RE0RA_1LB0RG_1RC1LC_0LD---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 25098518). vm_cast_no_check (eq_refl (Some true)). Qed.
