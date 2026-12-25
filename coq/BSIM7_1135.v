(* BSIM7_1135.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1135) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35240732345736 ops=21677034 p=12 *)
Lemma bsim_1135_00 : halts (TM_from_str "1RB1LD_0RC1RF_1RD1LD_1LE1RG_1RF0LD_0RA0RB_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21677050). vm_cast_no_check (eq_refl (Some true)). Qed.
