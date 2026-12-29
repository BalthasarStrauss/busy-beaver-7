(* BSIM7_12154.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12154) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=136513091502650 ops=29712966 p=12 *)
Lemma bsim_12154_00 : halts (TM_from_str "1RB0LA_1RC1LA_0RD0RE_0LE1RF_1LA1LG_0RB0RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29712982). vm_cast_no_check (eq_refl (Some true)). Qed.
