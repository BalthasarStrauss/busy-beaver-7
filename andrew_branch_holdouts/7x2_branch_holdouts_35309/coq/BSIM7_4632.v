(* BSIM7_4632.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4632) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59839313250 ops=54178490 p=12 *)
Lemma bsim_4632_00 : halts (TM_from_str "1RB0LG_1LC0RD_0RA1LD_1LE1RD_1LA0LF_0RE1LF_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54178506). vm_cast_no_check (eq_refl (Some true)). Qed.
