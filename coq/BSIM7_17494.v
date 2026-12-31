(* BSIM7_17494.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17494) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68551721007192 ops=24485977 p=12 *)
Lemma bsim_17494_00 : halts (TM_from_str "1RB0LC_1LA1LD_1LA---_1RG1LE_1RF1LD_0RD0RF_0LB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24485993). vm_cast_no_check (eq_refl (Some true)). Qed.
