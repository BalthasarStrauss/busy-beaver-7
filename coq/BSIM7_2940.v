(* BSIM7_2940.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2940) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56460861815 ops=22918873 p=12 *)
Lemma bsim_2940_00 : halts (TM_from_str "1RB0LF_1RC1RA_1LD0RB_---1LE_1LD1LF_0RG1LG_1LB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22918889). vm_cast_no_check (eq_refl (Some true)). Qed.
