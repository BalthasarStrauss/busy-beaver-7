(* BSIM7_3964.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3964) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49572911390996 ops=28944324 p=7 *)
Lemma bsim_3964_00 : halts (TM_from_str "1RB1LB_1RC0RD_1RD1LE_1LC1RA_---1LF_0LD1LG_1LB0LF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 28944340). vm_cast_no_check (eq_refl (Some true)). Qed.
