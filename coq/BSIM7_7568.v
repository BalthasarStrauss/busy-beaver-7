(* BSIM7_7568.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7568) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84744369002764 ops=24748261 p=12 *)
Lemma bsim_7568_00 : halts (TM_from_str "1RB0RD_1RC0RF_1LA0LC_0LC1LE_0LC---_1RG0RE_0RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24748277). vm_cast_no_check (eq_refl (Some true)). Qed.
