(* BSIM7_1482.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1482) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=325800956235 ops=2679200 p=12 *)
Lemma bsim_1482_00 : halts (TM_from_str "1RB1RG_1LC1RF_0RD1LB_0RA0RE_1RD1LE_---0LC_1RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2679216). vm_cast_no_check (eq_refl (Some true)). Qed.
