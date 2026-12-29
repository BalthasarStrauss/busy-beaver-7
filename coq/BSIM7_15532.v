(* BSIM7_15532.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15532) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67547773505625 ops=26701801 p=12 *)
Lemma bsim_15532_00 : halts (TM_from_str "1RB1LF_1RC0RB_1LD0RB_1LE0LC_1LA0RC_0LC1LG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26701817). vm_cast_no_check (eq_refl (Some true)). Qed.
