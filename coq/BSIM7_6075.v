(* BSIM7_6075.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6075) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73404074779 ops=20115964 p=12 *)
Lemma bsim_6075_00 : halts (TM_from_str "1RB0RF_0RC1RA_0LD1RE_1LE1LA_1RG1LF_1LE1LC_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20115980). vm_cast_no_check (eq_refl (Some true)). Qed.
