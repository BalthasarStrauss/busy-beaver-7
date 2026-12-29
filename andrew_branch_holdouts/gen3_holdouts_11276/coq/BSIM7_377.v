(* BSIM7_377.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 377) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=89247502480 ops=2754552 p=6 *)
Lemma bsim_377_00 : ~ halts (TM_from_str "1RB1LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---1LB") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 2754568). vm_cast_no_check (eq_refl (Some false)). Qed.
