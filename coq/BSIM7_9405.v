(* BSIM7_9405.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9405) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=186637389636301 ops=42237420 p=12 *)
Lemma bsim_9405_00 : halts (TM_from_str "1RB0RA_1LC1RF_0RD0LC_0LB0LE_1RD1RG_0RA1RE_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42237436). vm_cast_no_check (eq_refl (Some true)). Qed.
