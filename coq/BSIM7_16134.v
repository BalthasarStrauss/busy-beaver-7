(* BSIM7_16134.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16134) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7199073689506 ops=20344404 p=12 *)
Lemma bsim_16134_00 : halts (TM_from_str "1RB1RB_1RC0RG_1LD0RA_1LE0LD_1LF0RG_1RA---_0RE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20344420). vm_cast_no_check (eq_refl (Some true)). Qed.
