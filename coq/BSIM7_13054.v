(* BSIM7_13054.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13054) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112097368501 ops=32437362 p=12 *)
Lemma bsim_13054_00 : halts (TM_from_str "1RB0LC_1LA0RD_1RD1RB_1LE1LA_0LD1RF_---1RG_0RF0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32437378). vm_cast_no_check (eq_refl (Some true)). Qed.
