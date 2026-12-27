(* BSIM7_7096.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7096) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29466186555 ops=21550919 p=8 *)
Lemma bsim_7096_00 : halts (TM_from_str "1RB0RG_1LC---_0RF0LD_0LE0LE_1LC1RA_1LG1RC_0RE1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21550935). vm_cast_no_check (eq_refl (Some true)). Qed.
