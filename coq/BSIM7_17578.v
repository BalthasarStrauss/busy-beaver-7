(* BSIM7_17578.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17578) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26942824946729 ops=24820940 p=10 *)
Lemma bsim_17578_00 : halts (TM_from_str "1RB0RE_1LC0RG_0RD0LC_0LB1RE_1RF1LE_1RD0LD_1RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24820956). vm_cast_no_check (eq_refl (Some true)). Qed.
