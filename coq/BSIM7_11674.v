(* BSIM7_11674.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11674) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27881263000542 ops=20028406 p=12 *)
Lemma bsim_11674_00 : halts (TM_from_str "1RB1LB_1RC---_1RD1RF_1LE1LC_0RA0LD_0RG0LE_0RC1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20028422). vm_cast_no_check (eq_refl (Some true)). Qed.
