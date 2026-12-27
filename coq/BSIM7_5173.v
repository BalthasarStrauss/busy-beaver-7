(* BSIM7_5173.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5173) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=311515930936845 ops=31359331 p=12 *)
Lemma bsim_5173_00 : halts (TM_from_str "1RB1RF_1LC1RD_1LA0LB_1LC1LE_1RA0RE_0RG0RC_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31359347). vm_cast_no_check (eq_refl (Some true)). Qed.
