(* BSIM7_1536.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1536) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68557651454 ops=2864608 p=4 *)
Lemma bsim_1536_00 : halts (TM_from_str "1RB0RA_1RC0RF_0LD0RG_---1LE_1LF0LF_1RA0LE_1LC1LG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 2864624). vm_cast_no_check (eq_refl (Some true)). Qed.
