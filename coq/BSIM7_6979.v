(* BSIM7_6979.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6979) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75577312996152 ops=26519231 p=12 *)
Lemma bsim_6979_00 : halts (TM_from_str "1RB0LE_1LC0RA_1RF1RD_1RG1LA_1RC1LE_1RB0RE_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26519247). vm_cast_no_check (eq_refl (Some true)). Qed.
