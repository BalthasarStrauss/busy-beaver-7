(* BSIM7_11773.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11773) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68741832329308 ops=21593771 p=12 *)
Lemma bsim_11773_00 : halts (TM_from_str "1RB1LF_1RC0RF_1RD0RE_1LE0RB_---1LA_1LC0LG_1LA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21593787). vm_cast_no_check (eq_refl (Some true)). Qed.
