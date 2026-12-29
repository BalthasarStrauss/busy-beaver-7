(* BSIM7_5111.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5111) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=214457229927 ops=74590837 p=6 *)
Lemma bsim_5111_00 : halts (TM_from_str "1RB0RF_1LC0LG_0RD0LC_0LB1RE_0RA0RB_1RA0RD_---1RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 74590853). vm_cast_no_check (eq_refl (Some true)). Qed.
