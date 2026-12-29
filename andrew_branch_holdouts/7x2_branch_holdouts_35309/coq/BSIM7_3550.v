(* BSIM7_3550.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3550) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51081403473746 ops=31098899 p=12 *)
Lemma bsim_3550_00 : halts (TM_from_str "1RB0LG_1LC0RE_0RF0LD_0RE1LE_0LC1RC_1RA1RF_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31098915). vm_cast_no_check (eq_refl (Some true)). Qed.
