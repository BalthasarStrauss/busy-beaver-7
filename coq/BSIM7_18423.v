(* BSIM7_18423.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18423) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53224723503 ops=21211496 p=12 *)
Lemma bsim_18423_00 : halts (TM_from_str "1RB1RE_0LC1RA_---1LD_0LE0LF_0RA1LG_1LA1RE_1LC1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21211512). vm_cast_no_check (eq_refl (Some true)). Qed.
