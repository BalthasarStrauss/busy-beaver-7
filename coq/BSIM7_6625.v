(* BSIM7_6625.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6625) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58080648953254 ops=36842733 p=4 *)
Lemma bsim_6625_00 : halts (TM_from_str "1RB1LC_1RC0RB_1LD1LF_0LE0RA_1LA0LC_1LE0LG_0RA---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 36842749). vm_cast_no_check (eq_refl (Some true)). Qed.
