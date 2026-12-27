(* BSIM7_2250.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2250) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2317238964507 ops=31514380 p=12 *)
Lemma bsim_2250_00 : halts (TM_from_str "1RB0RE_1LB0RC_0LE1LD_1LC0LC_1RF0LG_0RA---_1RF1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31514396). vm_cast_no_check (eq_refl (Some true)). Qed.
