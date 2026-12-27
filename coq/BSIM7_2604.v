(* BSIM7_2604.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2604) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36589028673677 ops=29318821 p=12 *)
Lemma bsim_2604_00 : halts (TM_from_str "1RB1RE_1LC0LA_0LD1LC_1LA1LF_1RA0LD_1LG0RA_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29318837). vm_cast_no_check (eq_refl (Some true)). Qed.
