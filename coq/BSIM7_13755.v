(* BSIM7_13755.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13755) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5048680683185 ops=20947646 p=12 *)
Lemma bsim_13755_00 : halts (TM_from_str "1RB---_1LC1RD_1LD0LC_0RB0RE_0RF1LE_0RG0LG_0LA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20947662). vm_cast_no_check (eq_refl (Some true)). Qed.
