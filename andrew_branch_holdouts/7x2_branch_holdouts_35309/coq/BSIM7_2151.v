(* BSIM7_2151.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2151) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10089575351 ops=9698445 p=6 *)
Lemma bsim_2151_00 : halts (TM_from_str "1RB0LC_1LA1RF_1RD0LA_1LE---_1LA0RB_1RE1RG_0RE0RC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 9698461). vm_cast_no_check (eq_refl (Some true)). Qed.
