(* BSIM7_6471.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6471) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42734413701900 ops=33017427 p=12 *)
Lemma bsim_6471_00 : halts (TM_from_str "1RB0LD_1RC1RB_1LA0RA_1RF1LE_0LA0LE_1RF1RG_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33017443). vm_cast_no_check (eq_refl (Some true)). Qed.
