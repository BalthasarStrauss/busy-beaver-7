(* BSIM7_16467.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16467) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176982401 ops=21075994 p=12 *)
Lemma bsim_16467_00 : halts (TM_from_str "1RB1LC_0LC1LE_1RC0RD_1LB1RD_1LB0LF_1LG0LC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076010). vm_cast_no_check (eq_refl (Some true)). Qed.
