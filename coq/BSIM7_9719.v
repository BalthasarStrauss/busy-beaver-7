(* BSIM7_9719.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9719) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74878373010242 ops=40701527 p=7 *)
Lemma bsim_9719_00 : halts (TM_from_str "1RB1LE_0RC0RD_0LD0RC_1LA0RE_1LF0RE_1LG---_0LC1RD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 40701543). vm_cast_no_check (eq_refl (Some true)). Qed.
