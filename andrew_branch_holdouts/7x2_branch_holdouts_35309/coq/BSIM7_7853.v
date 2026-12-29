(* BSIM7_7853.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7853) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13056346127265011 ops=512434282 p=12 *)
Lemma bsim_7853_00 : halts (TM_from_str "1RB---_1LC1RA_1LE1RD_1RG0RB_1LF0LE_1RC0RG_0RC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 512434298). vm_cast_no_check (eq_refl (Some true)). Qed.
