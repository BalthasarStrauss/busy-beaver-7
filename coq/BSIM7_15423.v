(* BSIM7_15423.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15423) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39712586020233 ops=25364346 p=7 *)
Lemma bsim_15423_00 : halts (TM_from_str "1RB1RE_0LC---_1LD1LC_1RE0LF_1LF0RE_1LG1LB_0RA0LA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25364362). vm_cast_no_check (eq_refl (Some true)). Qed.
