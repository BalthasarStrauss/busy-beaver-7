(* BSIM7_14859.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14859) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86544420776 ops=22479068 p=12 *)
Lemma bsim_14859_00 : halts (TM_from_str "1RB0RF_1LC0RB_1RE1LD_0LC0LA_0RA0LC_1RG0LC_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22479084). vm_cast_no_check (eq_refl (Some true)). Qed.
