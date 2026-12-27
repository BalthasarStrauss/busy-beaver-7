(* BSIM7_2393.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2393) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51077261612014 ops=33065193 p=12 *)
Lemma bsim_2393_00 : halts (TM_from_str "1RB1LF_1RC1RA_1LD0RA_---1LE_1LG0RC_0LB1RG_0LA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33065209). vm_cast_no_check (eq_refl (Some true)). Qed.
