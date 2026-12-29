(* BSIM7_13023.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13023) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11425621162511 ops=28305658 p=12 *)
Lemma bsim_13023_00 : halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_1RE---_0LE0RA_0RD1LG_1LF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28305674). vm_cast_no_check (eq_refl (Some true)). Qed.
