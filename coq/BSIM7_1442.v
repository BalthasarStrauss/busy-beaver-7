(* BSIM7_1442.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1442) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32036848805424 ops=23524014 p=8 *)
Lemma bsim_1442_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD0RA_0LA1LF_1LC0LA_0LC1LG_0LF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23524030). vm_cast_no_check (eq_refl (Some true)). Qed.
