(* BSIM7_11299.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11299) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=173983669407657 ops=46821721 p=8 *)
Lemma bsim_11299_00 : halts (TM_from_str "1RB1RC_0RC1LF_1LD0RE_0LE---_1RA0RF_1LA0LG_0LE0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46821737). vm_cast_no_check (eq_refl (Some true)). Qed.
