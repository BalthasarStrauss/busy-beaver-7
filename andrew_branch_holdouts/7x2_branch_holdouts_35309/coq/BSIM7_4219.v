(* BSIM7_4219.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4219) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83746905345 ops=48019554 p=12 *)
Lemma bsim_4219_00 : halts (TM_from_str "1RB1RE_1LC0LG_1RD1LC_0RF0LE_1RA1LD_0RG1RE_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48019570). vm_cast_no_check (eq_refl (Some true)). Qed.
