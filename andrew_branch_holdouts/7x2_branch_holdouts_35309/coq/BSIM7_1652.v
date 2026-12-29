(* BSIM7_1652.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1652) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10013548341 ops=3980913 p=12 *)
Lemma bsim_1652_00 : halts (TM_from_str "1RB0LE_1LC0LF_0RA0LD_1LC1LG_1RC---_0LC0RE_0LB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 3980929). vm_cast_no_check (eq_refl (Some true)). Qed.
