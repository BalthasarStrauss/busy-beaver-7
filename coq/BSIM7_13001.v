(* BSIM7_13001.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13001) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32819452568791 ops=25970063 p=12 *)
Lemma bsim_13001_00 : halts (TM_from_str "1RB1RE_1LC1RG_0LE1RD_---0RE_1LF0RA_0LG0LF_0RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25970079). vm_cast_no_check (eq_refl (Some true)). Qed.
