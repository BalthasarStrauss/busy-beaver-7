(* BSIM7_6555.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6555) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20118572303068 ops=29384061 p=12 *)
Lemma bsim_6555_00 : halts (TM_from_str "1RB0LE_1LC1RF_---0LD_1LE1LG_1RB0RA_1RA0LB_1RG0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29384077). vm_cast_no_check (eq_refl (Some true)). Qed.
