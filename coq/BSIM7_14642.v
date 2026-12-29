(* BSIM7_14642.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14642) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33891378205964 ops=25633732 p=12 *)
Lemma bsim_14642_00 : halts (TM_from_str "1RB1LG_1RC0LB_1LD0RD_---0RE_0LA1RF_1LG1RB_1LB1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633748). vm_cast_no_check (eq_refl (Some true)). Qed.
