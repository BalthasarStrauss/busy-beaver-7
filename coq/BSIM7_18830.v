(* BSIM7_18830.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18830) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48884090977 ops=25112513 p=12 *)
Lemma bsim_18830_00 : halts (TM_from_str "1RB0RE_0RC0LF_1LD0LE_1LC---_1RA1RG_1RE1LB_1LC1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25112529). vm_cast_no_check (eq_refl (Some true)). Qed.
