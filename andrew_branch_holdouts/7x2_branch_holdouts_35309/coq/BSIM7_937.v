(* BSIM7_937.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 937) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92347210986 ops=1632990 p=12 *)
Lemma bsim_937_00 : halts (TM_from_str "1RB1LD_0RC0RB_0LD1RB_1LE1LF_0LA0RA_0LD1LG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633006). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92345609442 ops=1632990 p=12 *)
Lemma bsim_937_01 : halts (TM_from_str "1RB1LD_0RC0RB_0LD1RB_1LE1LF_0LA1LE_0LD0LG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633006). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92345609442 ops=1632990 p=12 *)
Lemma bsim_937_02 : halts (TM_from_str "1RB1LD_0RC0RB_0LD1RB_1LE1LF_0LA1LE_0LD1LG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633006). vm_cast_no_check (eq_refl (Some true)). Qed.
