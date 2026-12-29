(* BSIM7_945.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 945) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92347210993 ops=1632992 p=12 *)
Lemma bsim_945_00 : halts (TM_from_str "1RB1LG_0RC0RB_0LD1RB_1LE1LF_0LA0RF_---1LD_1LE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633008). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92347210993 ops=1632992 p=12 *)
Lemma bsim_945_01 : halts (TM_from_str "1RB1LG_0RC0RB_0LD1RB_1LE1LF_0LA0RF_---1LG_1LE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633008). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92347211013 ops=1632993 p=12 *)
Lemma bsim_945_02 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LG_0LA0RA_1LE1LC_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633009). vm_cast_no_check (eq_refl (Some true)). Qed.
