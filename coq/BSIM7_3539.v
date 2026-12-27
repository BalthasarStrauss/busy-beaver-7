(* BSIM7_3539.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3539) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3277774140692 ops=29865552 p=8 *)
Lemma bsim_3539_00 : halts (TM_from_str "1RB0LG_1RC0RB_1LD0RA_0LA0LE_1LD1RF_0LC1RD_1LF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29865568). vm_cast_no_check (eq_refl (Some true)). Qed.
