(* BSIM7_2377.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2377) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17048254054 ops=14766193 p=12 *)
Lemma bsim_2377_00 : halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1LE1RD_1LF0LA_0LG0LC_0RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 14766209). vm_cast_no_check (eq_refl (Some true)). Qed.
