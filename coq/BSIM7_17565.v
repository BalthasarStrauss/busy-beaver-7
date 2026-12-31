(* BSIM7_17565.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17565) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=158542011996870 ops=24616278 p=9 *)
Lemma bsim_17565_00 : halts (TM_from_str "1RB0RB_1LC1LE_1RE0LD_1LC0LF_0RA1RA_---0LG_0LC0RB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24616294). vm_cast_no_check (eq_refl (Some true)). Qed.
