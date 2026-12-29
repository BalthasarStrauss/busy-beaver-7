(* BSIM7_1301.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1301) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2207933187710841 ops=277955752 p=12 *)
Lemma bsim_1301_00 : halts (TM_from_str "1RB1LD_1RC0RF_1LA0RA_1RC1LE_1LD0LE_0RG0RE_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 277955768). vm_cast_no_check (eq_refl (Some true)). Qed.
