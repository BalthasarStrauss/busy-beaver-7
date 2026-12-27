(* BSIM7_9694.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9694) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119155139572934 ops=34414389 p=12 *)
Lemma bsim_9694_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_1LE0RG_1LG0RA_1LE---_1RG0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34414405). vm_cast_no_check (eq_refl (Some true)). Qed.
