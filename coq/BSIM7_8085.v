(* BSIM7_8085.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8085) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=171089810754 ops=34106662 p=12 *)
Lemma bsim_8085_00 : halts (TM_from_str "1RB1RA_1LC1RG_1LD1LB_0LE0LC_1RE1LF_---0RA_1RC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34106678). vm_cast_no_check (eq_refl (Some true)). Qed.
