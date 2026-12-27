(* BSIM7_2396.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2396) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93872398149 ops=33151568 p=6 *)
Lemma bsim_2396_00 : halts (TM_from_str "1RB0LD_1RC0RF_1LA1RA_0RE0LD_0LC0RG_1RE0RE_0RA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 33151584). vm_cast_no_check (eq_refl (Some true)). Qed.
