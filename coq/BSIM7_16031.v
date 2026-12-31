(* BSIM7_16031.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16031) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84926648296 ops=27866997 p=8 *)
Lemma bsim_16031_00 : halts (TM_from_str "1RB0RD_1LC1LE_1RG0LD_1RA1LF_---0RC_1LC1LD_0LF0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27867013). vm_cast_no_check (eq_refl (Some true)). Qed.
