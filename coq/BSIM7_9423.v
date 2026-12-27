(* BSIM7_9423.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9423) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118490902328051 ops=42344220 p=6 *)
Lemma bsim_9423_00 : halts (TM_from_str "1RB0RB_0RC1RF_1LD0RB_0LE0LD_1RA1LD_0RD0RG_0RE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 42344236). vm_cast_no_check (eq_refl (Some true)). Qed.
