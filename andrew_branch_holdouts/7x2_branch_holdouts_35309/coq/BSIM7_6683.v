(* BSIM7_6683.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6683) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34535012010 ops=180030447 p=8 *)
Lemma bsim_6683_00 : halts (TM_from_str "1RB0LE_0RC0RF_0LD0RA_1LA1LC_0LC1LG_1LA1RB_1LE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 180030463). vm_cast_no_check (eq_refl (Some true)). Qed.
