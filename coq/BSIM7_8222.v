(* BSIM7_8222.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8222) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1509441869628 ops=38451398 p=6 *)
Lemma bsim_8222_00 : halts (TM_from_str "1RB0LC_1LC0RD_1LD0RA_1RE0LA_0LE0RF_1RC1RG_1LD---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 38451414). vm_cast_no_check (eq_refl (Some true)). Qed.
