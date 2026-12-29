(* BSIM7_15235.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15235) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68719618305187 ops=24439741 p=12 *)
Lemma bsim_15235_00 : halts (TM_from_str "1RB1LG_1LC1RE_0RF1LD_1LA1RF_0RB1RC_---1RB_0RC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24439757). vm_cast_no_check (eq_refl (Some true)). Qed.
