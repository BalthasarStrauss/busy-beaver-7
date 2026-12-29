(* BSIM7_1923.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1923) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2407538000379 ops=7700076 p=12 *)
Lemma bsim_1923_00 : halts (TM_from_str "1RB1LC_1LC0RE_0LF0LD_1RA0LG_1RF0RE_1LA0RB_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7700092). vm_cast_no_check (eq_refl (Some true)). Qed.
