(* BSIM7_6186.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6186) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103079217293 ops=34603111 p=10 *)
Lemma bsim_6186_00 : halts (TM_from_str "1RB1RA_1RC1LB_1LD1RA_1LF1RE_---1RD_0RD1LG_1LA0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34603127). vm_cast_no_check (eq_refl (Some true)). Qed.
