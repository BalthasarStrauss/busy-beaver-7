(* BSIM7_5887.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5887) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27184312377289 ops=36865690 p=12 *)
Lemma bsim_5887_00 : halts (TM_from_str "1RB0RD_0LC0RF_1LD0RB_1RE1LD_---1RF_1RA0RG_1RB1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36865706). vm_cast_no_check (eq_refl (Some true)). Qed.
