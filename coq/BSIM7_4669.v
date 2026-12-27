(* BSIM7_4669.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4669) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=128655233903580 ops=25362126 p=10 *)
Lemma bsim_4669_00 : halts (TM_from_str "1RB0LA_0RC0LC_1RD1LA_0RE0LE_1RF0LG_1LD1RF_1RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25362142). vm_cast_no_check (eq_refl (Some true)). Qed.
