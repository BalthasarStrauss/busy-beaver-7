(* BSIM7_3487.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3487) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32037302148337 ops=22817443 p=12 *)
Lemma bsim_3487_00 : halts (TM_from_str "1RB---_0LC0RB_0RF0RD_1RE0LF_1LD1RA_0RG0LF_0LE0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22817459). vm_cast_no_check (eq_refl (Some true)). Qed.
