(* BSIM7_13397.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13397) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=124824399142 ops=31417829 p=12 *)
Lemma bsim_13397_00 : halts (TM_from_str "1RB1RG_1LC0LA_---0LD_1LE1RF_1RF1RC_1LA1RE_0RA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31417845). vm_cast_no_check (eq_refl (Some true)). Qed.
