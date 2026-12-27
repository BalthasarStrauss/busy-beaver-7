(* BSIM7_10949.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10949) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53352775063144 ops=46219117 p=12 *)
Lemma bsim_10949_00 : halts (TM_from_str "1RB0RE_0LC0RA_1RF1RD_0RE1RA_1RC0LG_1LA---_1LE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46219133). vm_cast_no_check (eq_refl (Some true)). Qed.
