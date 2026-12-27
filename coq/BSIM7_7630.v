(* BSIM7_7630.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7630) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6091349496406 ops=26340509 p=12 *)
Lemma bsim_7630_00 : halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_0LE0RE_1LA0LF_1LC1LG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26340525). vm_cast_no_check (eq_refl (Some true)). Qed.
