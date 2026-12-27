(* BSIM7_9670.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9670) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79672569516778 ops=31509899 p=7 *)
Lemma bsim_9670_00 : halts (TM_from_str "1RB0LC_1RC1RD_0LD1LG_0RF1LE_1LA0RE_0LG0LE_1LA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31509915). vm_cast_no_check (eq_refl (Some true)). Qed.
