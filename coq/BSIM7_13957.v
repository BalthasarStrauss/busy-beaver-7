(* BSIM7_13957.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13957) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66123825990236 ops=20996250 p=7 *)
Lemma bsim_13957_00 : halts (TM_from_str "1RB1RG_0RC1RD_0LD0RF_1LE1RA_1RA0LE_1RB0LA_0RF---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20996266). vm_cast_no_check (eq_refl (Some true)). Qed.
