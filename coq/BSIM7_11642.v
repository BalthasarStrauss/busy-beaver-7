(* BSIM7_11642.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11642) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120465510445292 ops=44855853 p=12 *)
Lemma bsim_11642_00 : halts (TM_from_str "1RB1LD_0RC0LB_0LD1LE_1LB0RD_1RF---_0RG1RE_1RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44855869). vm_cast_no_check (eq_refl (Some true)). Qed.
