(* BSIM7_1647.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1647) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1070046034267 ops=3919780 p=12 *)
Lemma bsim_1647_00 : halts (TM_from_str "1RB1RE_1RC1LD_1LD0RA_---0LE_1RF0LE_1RG0RF_0LB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 3919796). vm_cast_no_check (eq_refl (Some true)). Qed.
