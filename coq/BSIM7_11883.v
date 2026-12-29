(* BSIM7_11883.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11883) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2339927491215 ops=32065392 p=6 *)
Lemma bsim_11883_00 : halts (TM_from_str "1RB1LA_1LC0RE_0RB1LD_1RA0LG_1RF0LD_1LC0RF_---0LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 32065408). vm_cast_no_check (eq_refl (Some true)). Qed.
