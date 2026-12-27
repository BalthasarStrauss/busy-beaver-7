(* BSIM7_5000.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5000) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93480246975176 ops=24208114 p=12 *)
Lemma bsim_5000_00 : halts (TM_from_str "1RB1LE_0RC0LB_1RD0RF_1LA1RG_0LA1LD_1RC1RA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24208130). vm_cast_no_check (eq_refl (Some true)). Qed.
