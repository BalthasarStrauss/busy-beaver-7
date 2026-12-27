(* BSIM7_9449.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9449) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=177690061114489 ops=42456852 p=12 *)
Lemma bsim_9449_00 : halts (TM_from_str "1RB0RA_0RC0RF_1RD0LE_1LE1RA_1LC0LE_1LC0RG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42456868). vm_cast_no_check (eq_refl (Some true)). Qed.
