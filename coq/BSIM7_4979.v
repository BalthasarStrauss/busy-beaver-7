(* BSIM7_4979.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4979) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43186796487 ops=21075990 p=12 *)
Lemma bsim_4979_00 : halts (TM_from_str "1RB1LA_0RC1RF_1LD0LA_0RE0LA_---1LC_1RB0RG_1RD0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.
