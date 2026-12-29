(* BSIM7_13201.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13201) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92046606394701 ops=31097304 p=12 *)
Lemma bsim_13201_00 : halts (TM_from_str "1RB1LF_0LC0RB_1RE0RD_1LB---_1RA0RG_0LG1RG_1RC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31097320). vm_cast_no_check (eq_refl (Some true)). Qed.
