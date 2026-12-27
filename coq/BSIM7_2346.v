(* BSIM7_2346.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2346) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31923302116603 ops=32670338 p=12 *)
Lemma bsim_2346_00 : halts (TM_from_str "1RB1RG_1LC1LF_1RD1LB_---1RE_0RA1RD_1LB0RA_1RD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32670354). vm_cast_no_check (eq_refl (Some true)). Qed.
