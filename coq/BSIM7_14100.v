(* BSIM7_14100.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14100) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16088636637512 ops=23633766 p=12 *)
Lemma bsim_14100_00 : halts (TM_from_str "1RB0LE_1RC1RB_0LD0RB_---0RE_1LF0LG_1LA0LE_1LC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23633782). vm_cast_no_check (eq_refl (Some true)). Qed.
