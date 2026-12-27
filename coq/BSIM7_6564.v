(* BSIM7_6564.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6564) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38306913697139 ops=30716658 p=12 *)
Lemma bsim_6564_00 : halts (TM_from_str "1RB0RA_1LC0RE_1RE1LD_0LB0LF_1LD0RA_0LG---_0RB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30716674). vm_cast_no_check (eq_refl (Some true)). Qed.
