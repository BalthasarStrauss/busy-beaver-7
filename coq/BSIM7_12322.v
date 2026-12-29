(* BSIM7_12322.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12322) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27811402224110 ops=28025256 p=12 *)
Lemma bsim_12322_00 : halts (TM_from_str "1RB---_0RC1RF_1LD1RA_0LE0LD_1RA1LD_0RG0RB_0LE0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28025272). vm_cast_no_check (eq_refl (Some true)). Qed.
