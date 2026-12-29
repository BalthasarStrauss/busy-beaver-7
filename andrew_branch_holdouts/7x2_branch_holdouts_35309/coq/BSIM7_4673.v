(* BSIM7_4673.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4673) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54513314176 ops=54869837 p=12 *)
Lemma bsim_4673_00 : halts (TM_from_str "1RB1RF_1LC1RB_---0LD_0LE1LD_1RE0RA_1RG0LE_0RC1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54869853). vm_cast_no_check (eq_refl (Some true)). Qed.
