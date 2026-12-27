(* BSIM7_4012.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4012) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3004663381571 ops=20139075 p=12 *)
Lemma bsim_4012_00 : halts (TM_from_str "1RB0RA_1LC1LG_0LD0LC_1RD1RE_1LF0LE_---0LB_0LF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20139091). vm_cast_no_check (eq_refl (Some true)). Qed.
