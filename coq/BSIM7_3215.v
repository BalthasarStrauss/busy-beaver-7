(* BSIM7_3215.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3215) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85297895531578 ops=25155608 p=10 *)
Lemma bsim_3215_00 : halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RB_0RD1RF_0RE1LG_---0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25155624). vm_cast_no_check (eq_refl (Some true)). Qed.
