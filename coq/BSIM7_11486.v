(* BSIM7_11486.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11486) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101572166019841 ops=47496740 p=12 *)
Lemma bsim_11486_00 : halts (TM_from_str "1RB0LE_1RC0LF_1LD0RA_1LA1LC_1LD---_0LC1RG_0RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47496756). vm_cast_no_check (eq_refl (Some true)). Qed.
