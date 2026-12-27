(* BSIM7_8815.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8815) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78460923553709 ops=40684600 p=11 *)
Lemma bsim_8815_00 : halts (TM_from_str "1RB1LD_1RC0LB_1LD0RD_0RE1LB_1RF0LF_1RA1RG_---0RF") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 40684616). vm_cast_no_check (eq_refl (Some true)). Qed.
