(* BSIM7_5636.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5636) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48218509848437 ops=34646978 p=12 *)
Lemma bsim_5636_00 : halts (TM_from_str "1RB0LD_0RC0RB_1LD1RB_1LE0LG_1LF0LB_0RD0LD_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34646994). vm_cast_no_check (eq_refl (Some true)). Qed.
