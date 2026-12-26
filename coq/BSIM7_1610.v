(* BSIM7_1610.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1610) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301660310678 ops=24883587 p=12 *)
Lemma bsim_1610_00 : halts (TM_from_str "1RB1LE_1LC1RG_1RD0LB_0RA0LE_0RE0RF_1RC1LD_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24883603). vm_cast_no_check (eq_refl (Some true)). Qed.
