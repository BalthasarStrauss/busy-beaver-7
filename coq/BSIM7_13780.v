(* BSIM7_13780.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13780) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=51032036670026 ops=20737780 p=8 *)
Lemma bsim_13780_00 : ~ halts (TM_from_str "1RB1LC_1LA1RC_1RD0LA_0RA0RE_1RG1RF_0LG0LG_---1RA") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 20737796). vm_cast_no_check (eq_refl (Some false)). Qed.
