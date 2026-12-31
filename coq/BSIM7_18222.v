(* BSIM7_18222.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18222) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72476392462 ops=22234118 p=12 *)
Lemma bsim_18222_00 : halts (TM_from_str "1RB0RG_1LC0RA_0RE1LD_1LC1RB_---1RF_1LD1RE_1LG0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22234134). vm_cast_no_check (eq_refl (Some true)). Qed.
