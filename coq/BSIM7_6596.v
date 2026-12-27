(* BSIM7_6596.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6596) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=199805617570073 ops=34773187 p=12 *)
Lemma bsim_6596_00 : halts (TM_from_str "1RB0LG_1RC0LE_0RD0RE_1LE1RA_1RF0LE_0RB1LA_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34773203). vm_cast_no_check (eq_refl (Some true)). Qed.
