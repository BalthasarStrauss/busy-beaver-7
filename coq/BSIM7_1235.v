(* BSIM7_1235.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1235) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27925231635120 ops=21716795 p=12 *)
Lemma bsim_1235_00 : halts (TM_from_str "1RB1RG_0RC1RA_1LD1RA_0LE1RB_---1LF_1RD0LF_0RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21716811). vm_cast_no_check (eq_refl (Some true)). Qed.
