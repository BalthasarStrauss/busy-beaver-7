(* BSIM7_16240.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16240) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2753822440676 ops=21050311 p=12 *)
Lemma bsim_16240_00 : halts (TM_from_str "1RB0LC_0RC0RB_0LD0RA_1LE1LG_1RF0LD_0LA0RA_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21050327). vm_cast_no_check (eq_refl (Some true)). Qed.
