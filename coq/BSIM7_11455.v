(* BSIM7_11455.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11455) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=155555641352843 ops=47441702 p=7 *)
Lemma bsim_11455_00 : halts (TM_from_str "1RB0LG_1RC0RD_1RD1LE_1LE1RB_1LA1RF_---1LC_0LF1LD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 47441718). vm_cast_no_check (eq_refl (Some true)). Qed.
