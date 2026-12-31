(* BSIM7_16095.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16095) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12796322049963 ops=20163138 p=12 *)
Lemma bsim_16095_00 : halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_1LE1LF_0LC---_1LC0LA_1LB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20163154). vm_cast_no_check (eq_refl (Some true)). Qed.
