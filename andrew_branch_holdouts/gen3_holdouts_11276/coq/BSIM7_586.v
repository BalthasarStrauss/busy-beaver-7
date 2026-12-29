(* BSIM7_586.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 586) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6899338206372 ops=24641163 p=12 *)
Lemma bsim_586_00 : halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA0RG_1LA1LE_0RA1RB_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24641179). vm_cast_no_check (eq_refl (Some true)). Qed.
