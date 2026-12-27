(* BSIM7_9093.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9093) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62550028380184 ops=23115236 p=8 *)
Lemma bsim_9093_00 : halts (TM_from_str "1RB1RG_1LC0RB_1RG0LD_1LE0LF_1LF---_1LB0LC_0RG1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23115252). vm_cast_no_check (eq_refl (Some true)). Qed.
