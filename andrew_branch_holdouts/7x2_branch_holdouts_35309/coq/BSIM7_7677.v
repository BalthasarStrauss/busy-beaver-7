(* BSIM7_7677.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7677) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8769599067795923 ops=464766696 p=12 *)
Lemma bsim_7677_00 : halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_0RE0RF_1RB0LF_1RD0RG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 464766712). vm_cast_no_check (eq_refl (Some true)). Qed.
