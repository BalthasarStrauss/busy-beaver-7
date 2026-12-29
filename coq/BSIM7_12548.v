(* BSIM7_12548.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12548) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90714416993 ops=35615204 p=8 *)
Lemma bsim_12548_00 : halts (TM_from_str "1RB0RE_1RC1LB_0RD1LA_0LE---_1LF0LE_1RG1RB_1RA0RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35615220). vm_cast_no_check (eq_refl (Some true)). Qed.
