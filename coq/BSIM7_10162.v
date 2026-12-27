(* BSIM7_10162.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10162) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134481408492094 ops=35243882 p=12 *)
Lemma bsim_10162_00 : halts (TM_from_str "1RB0LG_1LC1RD_1RF1LA_0RE0LE_1LC1RF_1LD0RF_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35243898). vm_cast_no_check (eq_refl (Some true)). Qed.
