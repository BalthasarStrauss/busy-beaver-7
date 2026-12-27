(* BSIM7_3700.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3700) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44187613745 ops=25682065 p=12 *)
Lemma bsim_3700_00 : halts (TM_from_str "1RB1LG_1LC0LA_1LF1LD_0RE1LB_0RB1RE_---0LB_0RG1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25682081). vm_cast_no_check (eq_refl (Some true)). Qed.
