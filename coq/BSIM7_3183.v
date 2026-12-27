(* BSIM7_3183.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3183) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35184363708538 ops=21561625 p=12 *)
Lemma bsim_3183_00 : halts (TM_from_str "1RB0LC_1RC0RB_1LD1RG_0LF0LE_1LA0LD_1RF0RA_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21561641). vm_cast_no_check (eq_refl (Some true)). Qed.
