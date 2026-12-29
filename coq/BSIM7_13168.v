(* BSIM7_13168.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13168) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=99304723609693 ops=27450755 p=12 *)
Lemma bsim_13168_00 : halts (TM_from_str "1RB1RF_1LC1RG_1LD0LC_0RD1LE_1RA1RC_0RA1RD_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27450771). vm_cast_no_check (eq_refl (Some true)). Qed.
