(* BSIM7_12558.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12558) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29420107732 ops=36913565 p=4 *)
Lemma bsim_12558_00 : halts (TM_from_str "1RB0RE_1LC1RF_1RF0LD_1LE1LE_1LC0LE_0RG0RA_---0RE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 36913581). vm_cast_no_check (eq_refl (Some true)). Qed.
