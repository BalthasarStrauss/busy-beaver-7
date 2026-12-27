(* BSIM7_7876.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7876) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=133604206947843 ops=33044055 p=12 *)
Lemma bsim_7876_00 : halts (TM_from_str "1RB1LB_0LC0LA_1RG1RD_1RE---_0RF0RE_1LF1LA_1LG0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33044071). vm_cast_no_check (eq_refl (Some true)). Qed.
