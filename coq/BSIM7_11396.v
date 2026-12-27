(* BSIM7_11396.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11396) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156163577567182 ops=47225503 p=12 *)
Lemma bsim_11396_00 : halts (TM_from_str "1RB1LE_1RC1RE_1LD0RG_1LE0LD_1RF0LD_0RA1RF_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47225519). vm_cast_no_check (eq_refl (Some true)). Qed.
