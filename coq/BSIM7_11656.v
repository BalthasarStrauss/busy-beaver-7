(* BSIM7_11656.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11656) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138271631368618 ops=47441699 p=7 *)
Lemma bsim_11656_00 : halts (TM_from_str "1RB0RC_1RC0RF_1LD1RA_1LE1LD_1RF0LF_0LG1LC_---1LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 47441715). vm_cast_no_check (eq_refl (Some true)). Qed.
