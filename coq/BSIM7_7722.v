(* BSIM7_7722.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7722) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50987675205322 ops=28934876 p=12 *)
Lemma bsim_7722_00 : halts (TM_from_str "1RB0RF_1RC0LB_1LD0RE_---1LB_1RF1RE_1LG1RA_1LC1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28934892). vm_cast_no_check (eq_refl (Some true)). Qed.
