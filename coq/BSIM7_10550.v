(* BSIM7_10550.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10550) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30953539430 ops=21743569 p=12 *)
Lemma bsim_10550_00 : halts (TM_from_str "1RB0LF_0RC1RA_0RD0LE_1RE0RG_1LA0RC_0LE1LC_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21743585). vm_cast_no_check (eq_refl (Some true)). Qed.
