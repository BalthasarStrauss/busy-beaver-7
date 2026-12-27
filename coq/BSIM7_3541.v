(* BSIM7_3541.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3541) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57380664040729 ops=29942801 p=12 *)
Lemma bsim_3541_00 : halts (TM_from_str "1RB0RD_0RC0RG_1RD0LE_1RE1RG_1LC1RF_0LC---_0RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29942817). vm_cast_no_check (eq_refl (Some true)). Qed.
