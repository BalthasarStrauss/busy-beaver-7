(* BSIM7_922.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 922) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83724199962 ops=48019554 p=12 *)
Lemma bsim_922_00 : halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_1LG1RE_1RA1LF_0RD0LE_1LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48019570). vm_cast_no_check (eq_refl (Some true)). Qed.
