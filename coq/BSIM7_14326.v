(* BSIM7_14326.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14326) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21182286059489 ops=21384476 p=12 *)
Lemma bsim_14326_00 : halts (TM_from_str "1RB0LF_0RC0RB_1LD0RE_0LE0LB_1LA0LB_1LD0LG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21384492). vm_cast_no_check (eq_refl (Some true)). Qed.
