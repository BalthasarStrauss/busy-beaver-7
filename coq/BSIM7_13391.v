(* BSIM7_13391.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13391) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59566827841 ops=31010334 p=12 *)
Lemma bsim_13391_00 : halts (TM_from_str "1RB1RC_1LC0RA_1LG0LD_1LE0LA_1RF1LC_0RB1RE_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31010350). vm_cast_no_check (eq_refl (Some true)). Qed.
