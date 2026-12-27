(* BSIM7_9232.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9232) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29733572575170 ops=41514162 p=8 *)
Lemma bsim_9232_00 : halts (TM_from_str "1RB1LF_0LC1RE_1LA0RD_1LB1RE_0RD1RE_1LG0LA_---1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41514178). vm_cast_no_check (eq_refl (Some true)). Qed.
