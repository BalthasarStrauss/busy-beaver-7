(* BSIM7_11312.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11312) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152766212566932 ops=46821721 p=8 *)
Lemma bsim_11312_00 : halts (TM_from_str "1RB1RG_0RC1LD_1LD0RF_1LE0LE_0LF0LF_1RA0RD_---0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46821737). vm_cast_no_check (eq_refl (Some true)). Qed.
