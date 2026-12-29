(* BSIM7_12961.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12961) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51955391174678 ops=21393037 p=12 *)
Lemma bsim_12961_00 : halts (TM_from_str "1RB0RF_1RC1LD_1LB0RE_0LA0LB_0LA1RF_0RG0RC_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21393053). vm_cast_no_check (eq_refl (Some true)). Qed.
