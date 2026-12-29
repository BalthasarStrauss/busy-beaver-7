(* BSIM7_15430.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15430) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81104482165478 ops=26205205 p=12 *)
Lemma bsim_15430_00 : halts (TM_from_str "1RB0RA_1RC0LF_1RD0RG_1LE0LD_1LF1LD_1RA1RF_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26205221). vm_cast_no_check (eq_refl (Some true)). Qed.
