(* BSIM7_18621.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18621) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69440638041927 ops=23970627 p=10 *)
Lemma bsim_18621_00 : halts (TM_from_str "1RB1LG_1LC0LC_---1LD_0LE1LA_1RE0RF_1RC0RG_0LA1RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23970643). vm_cast_no_check (eq_refl (Some true)). Qed.
