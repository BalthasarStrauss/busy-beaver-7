(* BSIM7_5151.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5151) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=259708705642 ops=28521272 p=12 *)
Lemma bsim_5151_00 : halts (TM_from_str "1RB1LA_1RC1RE_1RD0RB_1LB1RG_1LD0LF_1LA1LE_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28521288). vm_cast_no_check (eq_refl (Some true)). Qed.
