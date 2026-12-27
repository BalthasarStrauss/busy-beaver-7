(* BSIM7_5827.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5827) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32325121155939 ops=33681215 p=12 *)
Lemma bsim_5827_00 : halts (TM_from_str "1RB1LB_1RC0LA_1LD1RF_0RA0RE_1RG1LB_1LA1RD_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33681231). vm_cast_no_check (eq_refl (Some true)). Qed.
