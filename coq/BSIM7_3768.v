(* BSIM7_3768.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3768) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51545914029 ops=34611632 p=10 *)
Lemma bsim_3768_00 : halts (TM_from_str "1RB1RF_0LC1LB_1RG0RD_1LE0LG_1RA---_1LG1RA_0RF1LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34611648). vm_cast_no_check (eq_refl (Some true)). Qed.
