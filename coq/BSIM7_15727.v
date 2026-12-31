(* BSIM7_15727.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15727) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70127127130691 ops=27238102 p=12 *)
Lemma bsim_15727_00 : halts (TM_from_str "1RB1LB_0RC0RD_1LA1LF_1RE0RD_1LC0RB_1LG---_0LE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27238118). vm_cast_no_check (eq_refl (Some true)). Qed.
