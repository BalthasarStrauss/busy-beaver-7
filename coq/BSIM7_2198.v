(* BSIM7_2198.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2198) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37266345193 ops=30981552 p=12 *)
Lemma bsim_2198_00 : halts (TM_from_str "1RB1LE_1RC0LA_1LD0RD_1RE0LC_1RF1LA_---0RG_0LC0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30981568). vm_cast_no_check (eq_refl (Some true)). Qed.
