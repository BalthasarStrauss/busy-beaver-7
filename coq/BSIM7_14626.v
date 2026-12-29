(* BSIM7_14626.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14626) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64682918219143 ops=25522283 p=12 *)
Lemma bsim_14626_00 : halts (TM_from_str "1RB0RE_1LC0RG_1LD0LD_1RE0LC_0RC0RF_1RA0LD_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25522299). vm_cast_no_check (eq_refl (Some true)). Qed.
