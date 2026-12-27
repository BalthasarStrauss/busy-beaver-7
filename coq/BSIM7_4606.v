(* BSIM7_4606.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4606) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112817728392517 ops=31765828 p=12 *)
Lemma bsim_4606_00 : halts (TM_from_str "1RB0LC_0RC1RA_1LD1LC_0LE1RG_---1LF_1RD0LF_1RB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31765844). vm_cast_no_check (eq_refl (Some true)). Qed.
