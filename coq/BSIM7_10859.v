(* BSIM7_10859.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10859) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97204405039198 ops=45634799 p=6 *)
Lemma bsim_10859_00 : halts (TM_from_str "1RB0RA_1LC1RF_0RE0LD_0LB0LG_1LB1RE_1LA1RG_0RA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 45634815). vm_cast_no_check (eq_refl (Some true)). Qed.
