(* BSIM7_13683.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13683) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35184489539285 ops=20229027 p=12 *)
Lemma bsim_13683_00 : halts (TM_from_str "1RB0RE_1LC1RA_1RD1LD_0LE0LC_0RF1RB_1RG0RB_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20229043). vm_cast_no_check (eq_refl (Some true)). Qed.
