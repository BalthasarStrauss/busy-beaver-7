(* BSIM7_1822.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1822) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1221699393608 ops=5999528 p=12 *)
Lemma bsim_1822_00 : halts (TM_from_str "1RB1LA_1LC1RE_1LD0LC_0RB0LC_0RA1RF_0RE1RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 5999544). vm_cast_no_check (eq_refl (Some true)). Qed.
