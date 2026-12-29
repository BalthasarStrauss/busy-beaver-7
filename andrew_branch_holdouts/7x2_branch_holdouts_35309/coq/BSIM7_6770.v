(* BSIM7_6770.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6770) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11207571933 ops=197492720 p=11 *)
Lemma bsim_6770_00 : halts (TM_from_str "1RB0RG_1RC0RF_1RD1LG_1LE1RB_1RF0LE_0LA---_1LF1RA") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 197492736). vm_cast_no_check (eq_refl (Some true)). Qed.
