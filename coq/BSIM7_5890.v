(* BSIM7_5890.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5890) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27184312377123 ops=36865690 p=12 *)
Lemma bsim_5890_00 : halts (TM_from_str "1RB1LB_0LC0RF_1LD0RB_1RE1LD_---1RF_1RG0RA_0RB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36865706). vm_cast_no_check (eq_refl (Some true)). Qed.
