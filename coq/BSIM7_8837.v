(* BSIM7_8837.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8837) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39335579402506 ops=40752785 p=12 *)
Lemma bsim_8837_00 : halts (TM_from_str "1RB1LA_1RC0RA_1LD0RB_0LE1LD_0LF0LG_0RA---_1LE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40752801). vm_cast_no_check (eq_refl (Some true)). Qed.
