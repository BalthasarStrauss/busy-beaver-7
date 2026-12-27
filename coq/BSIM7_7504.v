(* BSIM7_7504.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7504) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47435075959094 ops=23228747 p=12 *)
Lemma bsim_7504_00 : halts (TM_from_str "1RB1LD_1LC0LE_0RA1LB_0LC---_1LA1LF_1RE1RG_1RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23228763). vm_cast_no_check (eq_refl (Some true)). Qed.
