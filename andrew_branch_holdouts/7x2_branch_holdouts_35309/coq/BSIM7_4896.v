(* BSIM7_4896.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4896) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=158280588462 ops=65000952 p=12 *)
Lemma bsim_4896_00 : halts (TM_from_str "1RB1RF_1LC0RC_0RE0RD_1LE1LB_0RG1LF_1RA0LE_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65000968). vm_cast_no_check (eq_refl (Some true)). Qed.
