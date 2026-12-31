(* BSIM7_17154.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17154) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31622718725871 ops=23811822 p=12 *)
Lemma bsim_17154_00 : halts (TM_from_str "1RB1LE_1LC1LA_1LF0RD_0LD0RE_1LB1RD_0LG0LE_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23811838). vm_cast_no_check (eq_refl (Some true)). Qed.
