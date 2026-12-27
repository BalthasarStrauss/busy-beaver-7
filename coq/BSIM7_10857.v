(* BSIM7_10857.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10857) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72903334762293 ops=45634799 p=6 *)
Lemma bsim_10857_00 : halts (TM_from_str "1RB0RA_1LC0RF_0RE0LD_0LB0LF_1RF1RE_0RA0LG_1LE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 45634815). vm_cast_no_check (eq_refl (Some true)). Qed.
