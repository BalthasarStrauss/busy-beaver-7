(* BSIM7_3856.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3856) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=760671869 ops=34814493 p=12 *)
Lemma bsim_3856_00 : ~ halts (TM_from_str "1RB0RA_1LC1RA_---0LD_0LE1LF_1LA0LC_0RD0LG_1LE1LG") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 34814509). vm_cast_no_check (eq_refl (Some false)). Qed.
