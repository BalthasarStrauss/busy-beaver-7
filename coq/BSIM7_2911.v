(* BSIM7_2911.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2911) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13540914048182 ops=20735544 p=12 *)
Lemma bsim_2911_00 : halts (TM_from_str "1RB1LD_1RC1RE_0LA1RG_1LA0LD_0RF0RD_1RA0RB_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20735560). vm_cast_no_check (eq_refl (Some true)). Qed.
