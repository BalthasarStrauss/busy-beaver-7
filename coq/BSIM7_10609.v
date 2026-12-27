(* BSIM7_10609.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10609) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77851918585139 ops=29202594 p=12 *)
Lemma bsim_10609_00 : halts (TM_from_str "1RB1RE_0LC1LD_---1LD_1RA1LG_0LF0RA_1RG1RD_0LE1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29202610). vm_cast_no_check (eq_refl (Some true)). Qed.
