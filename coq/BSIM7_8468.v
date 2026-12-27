(* BSIM7_8468.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8468) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112833548464114 ops=40006130 p=12 *)
Lemma bsim_8468_00 : halts (TM_from_str "1RB1LG_1RC1RF_1LD0LD_0LE1LC_1RE1LF_1LA0RF_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40006146). vm_cast_no_check (eq_refl (Some true)). Qed.
