(* BSIM7_6239.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6239) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79164975616466 ops=37948458 p=12 *)
Lemma bsim_6239_00 : halts (TM_from_str "1RB0LD_1RC1RE_1LA1RB_0LC1LA_0RB0RF_1RG---_1LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37948474). vm_cast_no_check (eq_refl (Some true)). Qed.
