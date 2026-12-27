(* BSIM7_9258.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9258) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=186034254899218 ops=41524666 p=12 *)
Lemma bsim_9258_00 : halts (TM_from_str "1RB1RD_1RC---_1LD0RD_0RG0LE_1RG1LF_0LD1LF_0LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41524682). vm_cast_no_check (eq_refl (Some true)). Qed.
