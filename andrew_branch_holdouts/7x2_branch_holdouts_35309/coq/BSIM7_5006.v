(* BSIM7_5006.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5006) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=395638137629489 ops=70668036 p=12 *)
Lemma bsim_5006_00 : halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LC0RF_1RD1LA_1RE1RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70668052). vm_cast_no_check (eq_refl (Some true)). Qed.
