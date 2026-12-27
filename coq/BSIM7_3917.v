(* BSIM7_3917.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3917) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8215737454053 ops=22492747 p=12 *)
Lemma bsim_3917_00 : halts (TM_from_str "1RB1RG_1LC1RF_0RG1LD_1RE0LE_1LD1LB_---0RG_1LB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22492763). vm_cast_no_check (eq_refl (Some true)). Qed.
