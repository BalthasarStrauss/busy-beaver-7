(* BSIM7_7152.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7152) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37124579253205 ops=28022324 p=8 *)
Lemma bsim_7152_00 : halts (TM_from_str "1RB---_0RC1LD_1LD1RE_1LB0LD_1RA1RF_0RG1RE_0LB1RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28022340). vm_cast_no_check (eq_refl (Some true)). Qed.
