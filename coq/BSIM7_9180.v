(* BSIM7_9180.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9180) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57698495796089 ops=34862485 p=12 *)
Lemma bsim_9180_00 : halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA0RD_1RC1RG_0LA0RG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34862501). vm_cast_no_check (eq_refl (Some true)). Qed.
