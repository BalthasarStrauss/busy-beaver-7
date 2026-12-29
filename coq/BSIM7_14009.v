(* BSIM7_14009.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14009) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17066010947255 ops=23396492 p=8 *)
Lemma bsim_14009_00 : halts (TM_from_str "1RB0LE_1RC---_1LD0RC_1LF1RA_0RD1RE_0LA0LG_1LC1LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23396508). vm_cast_no_check (eq_refl (Some true)). Qed.
