(* BSIM7_3971.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3971) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117671384481511 ops=36179588 p=12 *)
Lemma bsim_3971_00 : halts (TM_from_str "1RB0RG_1LC1RB_1LG0RD_1RA1RE_1LF1RC_0LD0LF_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36179604). vm_cast_no_check (eq_refl (Some true)). Qed.
