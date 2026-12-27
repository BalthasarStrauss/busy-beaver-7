(* BSIM7_6209.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6209) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22544518951 ops=37749062 p=8 *)
Lemma bsim_6209_00 : halts (TM_from_str "1RB0LC_0RC0RA_1RD1LA_0LE0RG_0RB1LF_1RA1LE_1RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 37749078). vm_cast_no_check (eq_refl (Some true)). Qed.
