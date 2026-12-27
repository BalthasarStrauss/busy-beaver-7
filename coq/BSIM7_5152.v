(* BSIM7_5152.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5152) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12472758177455 ops=28742941 p=12 *)
Lemma bsim_5152_00 : halts (TM_from_str "1RB---_0LC0LB_1RD1LB_0RE0RF_1LC1RD_1RG0RA_1LB1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28742957). vm_cast_no_check (eq_refl (Some true)). Qed.
