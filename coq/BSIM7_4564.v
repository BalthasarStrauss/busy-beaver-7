(* BSIM7_4564.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4564) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109545923571142 ops=26335784 p=12 *)
Lemma bsim_4564_00 : halts (TM_from_str "1RB1RD_1RC1LB_1RD0RB_1LE0RG_0LA1LF_0RD0LF_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26335800). vm_cast_no_check (eq_refl (Some true)). Qed.
