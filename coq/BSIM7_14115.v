(* BSIM7_14115.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14115) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15912980114176 ops=23823031 p=12 *)
Lemma bsim_14115_00 : halts (TM_from_str "1RB0RG_1RC1RF_0RD---_1RE0LF_1LD0RA_1LD0RE_1LG0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23823047). vm_cast_no_check (eq_refl (Some true)). Qed.
