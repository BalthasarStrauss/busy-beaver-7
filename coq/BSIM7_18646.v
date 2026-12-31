(* BSIM7_18646.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18646) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53899836636843 ops=24160029 p=12 *)
Lemma bsim_18646_00 : halts (TM_from_str "1RB0LC_0RC---_1LD0LE_1LE0LG_1RF1RE_1LA0RE_0LF1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24160045). vm_cast_no_check (eq_refl (Some true)). Qed.
