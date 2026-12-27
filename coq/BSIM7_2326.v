(* BSIM7_2326.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2326) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74741880641 ops=32437162 p=12 *)
Lemma bsim_2326_00 : halts (TM_from_str "1RB1RF_1RC0RG_0LC1LD_0RA0LE_1RE1LA_---1LE_1LC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32437178). vm_cast_no_check (eq_refl (Some true)). Qed.
