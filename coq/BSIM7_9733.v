(* BSIM7_9733.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9733) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73652325979 ops=42729756 p=12 *)
Lemma bsim_9733_00 : halts (TM_from_str "1RB1RG_0LC1RF_0LF1LD_1LE---_1LA0RA_1LC1RE_1LF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42729772). vm_cast_no_check (eq_refl (Some true)). Qed.
