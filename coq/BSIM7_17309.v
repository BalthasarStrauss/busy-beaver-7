(* BSIM7_17309.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17309) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35184430810936 ops=20322141 p=10 *)
Lemma bsim_17309_00 : halts (TM_from_str "1RB1LF_1RC1RC_0RD1RG_1RE1RD_1LA0RD_1LG1LA_---0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20322157). vm_cast_no_check (eq_refl (Some true)). Qed.
