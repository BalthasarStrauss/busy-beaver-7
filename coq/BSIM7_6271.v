(* BSIM7_6271.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6271) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19470901896304 ops=21788871 p=12 *)
Lemma bsim_6271_00 : halts (TM_from_str "1RB1RF_1RC0RA_1LD1RB_0RA0LE_0LD1LE_0LD1RG_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21788887). vm_cast_no_check (eq_refl (Some true)). Qed.
