(* BSIM7_4447.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4447) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68758537678 ops=26823617 p=12 *)
Lemma bsim_4447_00 : halts (TM_from_str "1RB1LC_1LA0LE_0RD0RF_1LE1LB_1LG1RA_1RC1RC_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26823633). vm_cast_no_check (eq_refl (Some true)). Qed.
