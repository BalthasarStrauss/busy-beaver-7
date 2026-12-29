(* BSIM7_13834.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13834) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106388303166639 ops=22475799 p=7 *)
Lemma bsim_13834_00 : halts (TM_from_str "1RB0LA_1RC0RE_0RD1RF_1LD0LE_0RC1LA_1RG1LE_---0LF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22475815). vm_cast_no_check (eq_refl (Some true)). Qed.
