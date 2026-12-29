(* BSIM7_4683.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4683) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123305248416 ops=55392465 p=12 *)
Lemma bsim_4683_00 : halts (TM_from_str "1RB1RF_1RC0RF_1LD1LC_---0LE_1RF1LE_1RA0LG_0RE1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 55392481). vm_cast_no_check (eq_refl (Some true)). Qed.
