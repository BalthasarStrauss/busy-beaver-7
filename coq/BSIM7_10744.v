(* BSIM7_10744.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10744) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156372213008232 ops=45048773 p=12 *)
Lemma bsim_10744_00 : halts (TM_from_str "1RB1LD_1LC1RF_0LD0LC_1RE1RB_0RD0RA_1LE0RG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45048789). vm_cast_no_check (eq_refl (Some true)). Qed.
