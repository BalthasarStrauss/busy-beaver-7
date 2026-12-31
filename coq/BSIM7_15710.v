(* BSIM7_15710.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15710) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26656110492297 ops=27162092 p=12 *)
Lemma bsim_15710_00 : halts (TM_from_str "1RB0RE_1RC---_1LD0RE_1LE0LD_1RF0LF_0RG0RC_0LC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27162108). vm_cast_no_check (eq_refl (Some true)). Qed.
