(* BSIM7_12089.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12089) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1728726672299 ops=21645546 p=12 *)
Lemma bsim_12089_00 : halts (TM_from_str "1RB0RG_1LB0RC_1LD1LC_1RE0LC_0LE1RF_0RA0RB_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21645562). vm_cast_no_check (eq_refl (Some true)). Qed.
