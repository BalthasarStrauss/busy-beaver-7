(* BSIM7_14613.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14613) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20932927929 ops=25425051 p=5 *)
Lemma bsim_14613_00 : halts (TM_from_str "1RB0RF_1RC1RB_1LD0LE_0RA1LC_0LB0LE_---1RG_1RA0RG") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 25425067). vm_cast_no_check (eq_refl (Some true)). Qed.
