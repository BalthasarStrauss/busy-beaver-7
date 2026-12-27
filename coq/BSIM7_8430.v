(* BSIM7_8430.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8430) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67785744462346 ops=39749795 p=12 *)
Lemma bsim_8430_00 : halts (TM_from_str "1RB0RG_0RC---_0RD0LF_1RE1RF_1LC1RA_0LE1RE_1RE0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39749811). vm_cast_no_check (eq_refl (Some true)). Qed.
