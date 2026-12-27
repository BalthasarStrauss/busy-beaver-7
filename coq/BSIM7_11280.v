(* BSIM7_11280.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11280) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152766212566933 ops=46821721 p=8 *)
Lemma bsim_11280_00 : halts (TM_from_str "1RB0LE_0RC1LG_1LD0RE_1LA---_1RF1RG_1RB1RC_1LA0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46821737). vm_cast_no_check (eq_refl (Some true)). Qed.
