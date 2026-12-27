(* BSIM7_3302.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3302) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737622574654 ops=37815320 p=12 *)
Lemma bsim_3302_00 : halts (TM_from_str "1RB0RE_0RC1RD_1LD---_1LE0LG_1RA0LF_1LE1RG_1LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37815336). vm_cast_no_check (eq_refl (Some true)). Qed.
