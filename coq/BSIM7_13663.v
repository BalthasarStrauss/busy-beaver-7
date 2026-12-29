(* BSIM7_13663.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13663) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85548209715703 ops=22503845 p=12 *)
Lemma bsim_13663_00 : halts (TM_from_str "1RB0LA_1RC0LA_0RD---_1LE1RE_1RF1RB_1LG0RF_1LA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22503861). vm_cast_no_check (eq_refl (Some true)). Qed.
