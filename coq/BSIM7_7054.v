(* BSIM7_7054.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7054) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=149671141442473 ops=35719217 p=10 *)
Lemma bsim_7054_00 : halts (TM_from_str "1RB0RE_1LC0RA_1RE0LD_1LC1LG_1RA1RF_1LB0LA_1LC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35719233). vm_cast_no_check (eq_refl (Some true)). Qed.
