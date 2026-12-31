(* BSIM7_17548.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17548) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23212051897 ops=22311134 p=10 *)
Lemma bsim_17548_00 : halts (TM_from_str "1RB1LE_1RC0LD_1RD0LA_0LC0RF_1LD1LC_1RB1RG_0LC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22311150). vm_cast_no_check (eq_refl (Some true)). Qed.
