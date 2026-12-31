(* BSIM7_16510.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16510) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=22900486101 ops=22092242 p=10 *)
Lemma bsim_16510_00 : ~ halts (TM_from_str "1RB0LE_0LB0RC_1RD---_1LA1RG_0LF1LA_1RF0RG_1RD1RA") c0.
Proof. apply (accel_nonhalts _ 10 (N.to_nat 200000) 22092258). vm_cast_no_check (eq_refl (Some false)). Qed.
