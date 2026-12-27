(* BSIM7_9948.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9948) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211106408708046 ops=43481231 p=8 *)
Lemma bsim_9948_00 : halts (TM_from_str "1RB1LD_1LC0RG_0RB0LD_1RE---_0LF1LE_1RC1LA_1RB0LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 43481247). vm_cast_no_check (eq_refl (Some true)). Qed.
