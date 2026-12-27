(* BSIM7_7709.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7709) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=144697043415 ops=28659103 p=12 *)
Lemma bsim_7709_00 : halts (TM_from_str "1RB1RD_1RC1LF_1RD1RB_1LE0LB_---1LD_1RF1RG_0LE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28659119). vm_cast_no_check (eq_refl (Some true)). Qed.
