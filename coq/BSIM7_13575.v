(* BSIM7_13575.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13575) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52130173636 ops=21513620 p=12 *)
Lemma bsim_13575_00 : halts (TM_from_str "1RB0RF_1LC1RD_1RE1LD_0LC0LA_0LF1RC_1RA1LG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21513636). vm_cast_no_check (eq_refl (Some true)). Qed.
