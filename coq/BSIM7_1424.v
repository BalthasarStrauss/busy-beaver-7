(* BSIM7_1424.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1424) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93488343170 ops=22986864 p=6 *)
Lemma bsim_1424_00 : halts (TM_from_str "1RB0RE_1LC1RF_1LD0LB_0LE1RF_1RF1RG_0RA0LC_1RA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 22986880). vm_cast_no_check (eq_refl (Some true)). Qed.
