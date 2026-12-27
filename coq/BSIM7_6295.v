(* BSIM7_6295.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6295) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11517145530549 ops=25550026 p=10 *)
Lemma bsim_6295_00 : halts (TM_from_str "1RB0LF_0RC0RA_1LD0RG_0LD0LE_1LF---_1LA0LE_0RB0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25550042). vm_cast_no_check (eq_refl (Some true)). Qed.
