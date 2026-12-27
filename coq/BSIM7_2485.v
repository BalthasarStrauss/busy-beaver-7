(* BSIM7_2485.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2485) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=309545023465 ops=34272939 p=12 *)
Lemma bsim_2485_00 : halts (TM_from_str "1RB0LF_1LC0RF_0LE1LD_1LC1LA_1LA1LE_1RC0LG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34272955). vm_cast_no_check (eq_refl (Some true)). Qed.
