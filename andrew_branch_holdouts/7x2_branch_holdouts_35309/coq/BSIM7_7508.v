(* BSIM7_7508.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7508) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=779078929941134 ops=363505002 p=8 *)
Lemma bsim_7508_00 : halts (TM_from_str "1RB0RF_1RC0RA_1LD0RB_0LE0LC_0LA0LC_1RA0RG_1LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 363505018). vm_cast_no_check (eq_refl (Some true)). Qed.
