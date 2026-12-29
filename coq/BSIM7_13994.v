(* BSIM7_13994.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13994) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3923243419030 ops=23265083 p=11 *)
Lemma bsim_13994_00 : halts (TM_from_str "1RB1RA_1LC0RE_0LD1LC_1LE0LG_0RF1RE_0RB1RA_---0LA") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 23265099). vm_cast_no_check (eq_refl (Some true)). Qed.
