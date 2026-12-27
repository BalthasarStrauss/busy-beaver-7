(* BSIM7_11031.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11031) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52187299713 ops=22582866 p=10 *)
Lemma bsim_11031_00 : halts (TM_from_str "1RB0LB_1LC0LE_---0LD_1RD1RB_1RF1LE_1LA0RG_1RF1RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22582882). vm_cast_no_check (eq_refl (Some true)). Qed.
