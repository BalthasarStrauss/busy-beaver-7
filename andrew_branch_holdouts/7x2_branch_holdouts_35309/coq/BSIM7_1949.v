(* BSIM7_1949.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1949) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2859463615077 ops=7871937 p=12 *)
Lemma bsim_1949_00 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1RB_1RE1LE_---0LF_0LA1LF_1RF1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7871953). vm_cast_no_check (eq_refl (Some true)). Qed.
