(* BSIM7_12238.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12238) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=47013846462 ops=39927612 p=9 *)
Lemma bsim_12238_00 : ~ halts (TM_from_str "1RB0LE_0RC---_1RD1LC_1LA0RF_1RE0LC_0LG1RF_1RA1RC") c0.
Proof. apply (accel_nonhalts _ 9 (N.to_nat 200000) 39927628). vm_cast_no_check (eq_refl (Some false)). Qed.
