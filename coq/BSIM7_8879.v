(* BSIM7_8879.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8879) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25044164597 ops=40881170 p=8 *)
Lemma bsim_8879_00 : halts (TM_from_str "1RB0RA_1LC0RG_1RE0LD_0LE1RF_1LC1RB_0LB---_1RA0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40881186). vm_cast_no_check (eq_refl (Some true)). Qed.
