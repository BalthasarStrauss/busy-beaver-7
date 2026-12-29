(* BSIM7_12118.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12118) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9242044609912 ops=24556165 p=12 *)
Lemma bsim_12118_00 : halts (TM_from_str "1RB0RE_1LC1LF_1LG0LD_1RD0LE_1RF1RA_1LB0RA_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24556181). vm_cast_no_check (eq_refl (Some true)). Qed.
