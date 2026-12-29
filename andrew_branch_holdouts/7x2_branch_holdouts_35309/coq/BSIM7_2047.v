(* BSIM7_2047.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2047) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2859463615076 ops=8335032 p=12 *)
Lemma bsim_2047_00 : halts (TM_from_str "1RB1LE_0LC1LB_1RD1LA_0RE0RD_1LF1RD_1RG1LG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 8335048). vm_cast_no_check (eq_refl (Some true)). Qed.
