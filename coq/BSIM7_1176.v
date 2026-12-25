(* BSIM7_1176.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1176) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9187305981835 ops=21617814 p=6 *)
Lemma bsim_1176_00 : halts (TM_from_str "1RB0LC_1LA0RE_1LD---_1RE0LF_1RB0RA_1LE0LG_1LF1LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 21617830). vm_cast_no_check (eq_refl (Some true)). Qed.
