(* BSIM7_17530.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17530) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33523195852790 ops=20383496 p=12 *)
Lemma bsim_17530_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LA0RE_1LA1LC_1RF1RG_0RA1RF_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20383512). vm_cast_no_check (eq_refl (Some true)). Qed.
