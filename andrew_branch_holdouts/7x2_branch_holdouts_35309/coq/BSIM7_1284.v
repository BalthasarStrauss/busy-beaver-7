(* BSIM7_1284.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1284) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=514716979293 ops=2359293 p=12 *)
Lemma bsim_1284_00 : halts (TM_from_str "1RB1LD_1LC0RF_0LB1RA_1RE0LD_0RC1RG_1LE1RD_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2359309). vm_cast_no_check (eq_refl (Some true)). Qed.
