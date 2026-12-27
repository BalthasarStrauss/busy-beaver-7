(* BSIM7_4499.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4499) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13193799010491 ops=34600205 p=12 *)
Lemma bsim_4499_00 : halts (TM_from_str "1RB1LD_1RC1RB_1LA0RB_0LC1LE_0LF1LD_0LG1LD_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34600221). vm_cast_no_check (eq_refl (Some true)). Qed.
