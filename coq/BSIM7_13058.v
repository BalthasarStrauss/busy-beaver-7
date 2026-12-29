(* BSIM7_13058.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13058) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=126595171860198 ops=32735303 p=10 *)
Lemma bsim_13058_00 : halts (TM_from_str "1RB0RD_0RC1RF_0LD---_1LE1RG_1LA0LB_1LE1RA_0RE0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 32735319). vm_cast_no_check (eq_refl (Some true)). Qed.
