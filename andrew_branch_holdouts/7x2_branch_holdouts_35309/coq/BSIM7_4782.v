(* BSIM7_4782.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4782) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=7957634763 ops=60895817 p=12 *)
Lemma bsim_4782_00 : ~ halts (TM_from_str "1RB1LB_1LC0RB_0LD0RA_1RA1LE_0RD0LF_0LD0LG_---0LC") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 60895833). vm_cast_no_check (eq_refl (Some false)). Qed.
