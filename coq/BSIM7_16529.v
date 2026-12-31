(* BSIM7_16529.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16529) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10795184770746 ops=22153603 p=12 *)
Lemma bsim_16529_00 : halts (TM_from_str "1RB0LB_0RC0LF_1LD0RD_1RE---_1LG1LF_0LG0LA_1RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22153619). vm_cast_no_check (eq_refl (Some true)). Qed.
