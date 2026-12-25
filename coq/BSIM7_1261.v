(* BSIM7_1261.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1261) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27831872313768 ops=22674293 p=12 *)
Lemma bsim_1261_00 : halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB0LD_1RF1LA_1RG0LG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22674309). vm_cast_no_check (eq_refl (Some true)). Qed.
