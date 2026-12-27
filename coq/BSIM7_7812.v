(* BSIM7_7812.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7812) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23467803692621 ops=31390382 p=12 *)
Lemma bsim_7812_00 : halts (TM_from_str "1RB---_1LC1LB_1RD0LB_0RA1RE_1RF1RG_1RC0RE_1LF1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31390398). vm_cast_no_check (eq_refl (Some true)). Qed.
