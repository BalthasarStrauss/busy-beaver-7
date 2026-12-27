(* BSIM7_2544.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2544) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4414600795918 ops=22185729 p=12 *)
Lemma bsim_2544_00 : halts (TM_from_str "1RB0LD_1RC1RE_1LA0RF_1LC1LD_0RA1RB_1RG0RA_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22185745). vm_cast_no_check (eq_refl (Some true)). Qed.
