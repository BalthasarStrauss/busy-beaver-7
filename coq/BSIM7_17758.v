(* BSIM7_17758.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17758) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301572419038 ops=24883587 p=12 *)
Lemma bsim_17758_00 : halts (TM_from_str "1RB0RF_1LC0RG_1LD0LC_1RE0LC_0RA0LA_1RD1LE_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24883603). vm_cast_no_check (eq_refl (Some true)). Qed.
