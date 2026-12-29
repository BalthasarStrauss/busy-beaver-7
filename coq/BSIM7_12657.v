(* BSIM7_12657.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12657) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17778398820176 ops=26106206 p=12 *)
Lemma bsim_12657_00 : halts (TM_from_str "1RB---_1RC1RA_1RD0RD_0RE1RD_1LF1RB_0LG0LF_1RC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26106222). vm_cast_no_check (eq_refl (Some true)). Qed.
