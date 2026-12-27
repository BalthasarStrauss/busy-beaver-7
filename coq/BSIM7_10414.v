(* BSIM7_10414.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10414) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=535535597742805 ops=44465061 p=12 *)
Lemma bsim_10414_00 : halts (TM_from_str "1RB0RF_1LC1RF_0LD0LB_1RE1RG_0RA0LE_0RC0RD_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44465077). vm_cast_no_check (eq_refl (Some true)). Qed.
