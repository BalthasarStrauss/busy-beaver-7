(* BSIM7_8660.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8660) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=345045934718797 ops=40306008 p=8 *)
Lemma bsim_8660_00 : halts (TM_from_str "1RB1LC_1RC1RF_0LD0RD_1LA1LE_0RG0LA_0RB1RE_---0LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40306024). vm_cast_no_check (eq_refl (Some true)). Qed.
