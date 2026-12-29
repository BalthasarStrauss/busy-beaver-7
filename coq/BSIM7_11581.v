(* BSIM7_11581.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11581) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107752296110777 ops=33088399 p=12 *)
Lemma bsim_11581_00 : halts (TM_from_str "1RB1LF_1LC0RA_1LD0LB_0LE1LA_1LA---_1RG0LG_0RE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33088415). vm_cast_no_check (eq_refl (Some true)). Qed.
