(* BSIM7_7659.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7659) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26656152073419 ops=27139717 p=12 *)
Lemma bsim_7659_00 : halts (TM_from_str "1RB0RA_1LC0RC_0LG0LD_1RE0LB_0LF---_1RA1RA_0RF1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27139733). vm_cast_no_check (eq_refl (Some true)). Qed.
