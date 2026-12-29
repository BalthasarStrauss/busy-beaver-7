(* BSIM7_15327.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15327) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29203601383515 ops=24217311 p=8 *)
Lemma bsim_15327_00 : halts (TM_from_str "1RB0LF_1RC1RF_1LD0LA_1LE0LD_1RE0RA_0LE1RG_1RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24217327). vm_cast_no_check (eq_refl (Some true)). Qed.
