(* BSIM7_8497.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8497) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=181057413088 ops=40151567 p=12 *)
Lemma bsim_8497_00 : halts (TM_from_str "1RB0LB_1RC0RG_1RD1RA_1LE0RF_---0LD_1LG1RD_1LB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40151583). vm_cast_no_check (eq_refl (Some true)). Qed.
