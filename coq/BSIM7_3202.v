(* BSIM7_3202.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3202) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22850663289132 ops=24467588 p=10 *)
Lemma bsim_3202_00 : halts (TM_from_str "1RB0LD_1RC0RB_1LD1RF_1RA1LE_1RC0LE_1RG0RD_---0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24467604). vm_cast_no_check (eq_refl (Some true)). Qed.
