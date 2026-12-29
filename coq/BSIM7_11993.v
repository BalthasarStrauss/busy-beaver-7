(* BSIM7_11993.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11993) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74903240280733 ops=27111593 p=10 *)
Lemma bsim_11993_00 : halts (TM_from_str "1RB1LC_1RC0RE_1RD0LC_1LE0RA_0RG1RF_0RC1LA_0RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27111609). vm_cast_no_check (eq_refl (Some true)). Qed.
