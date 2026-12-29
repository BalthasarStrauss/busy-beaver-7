(* BSIM7_14354.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14354) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100879000960712 ops=24315933 p=12 *)
Lemma bsim_14354_00 : halts (TM_from_str "1RB1LE_0RC0RE_1RD1RG_1LD1RA_1LF0LE_1RD0LB_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24315949). vm_cast_no_check (eq_refl (Some true)). Qed.
