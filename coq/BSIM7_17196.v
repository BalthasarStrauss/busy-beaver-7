(* BSIM7_17196.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17196) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26062584838160 ops=24000007 p=12 *)
Lemma bsim_17196_00 : halts (TM_from_str "1RB1LA_1LC1RF_0RB0LD_0RE0LD_0LB0RG_0RA1RD_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24000023). vm_cast_no_check (eq_refl (Some true)). Qed.
