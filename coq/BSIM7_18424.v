(* BSIM7_18424.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18424) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53219400139 ops=21211789 p=12 *)
Lemma bsim_18424_00 : halts (TM_from_str "1RB1RE_0LC1RA_1LC1LD_0LE1RE_0RA1LF_0LG0LA_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21211805). vm_cast_no_check (eq_refl (Some true)). Qed.
