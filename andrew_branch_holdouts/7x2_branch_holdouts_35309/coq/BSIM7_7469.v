(* BSIM7_7469.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7469) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1750724769217 ops=355563447 p=6 *)
Lemma bsim_7469_00 : halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_0LB1RE_0RA1RG_1RA1RD_1LF---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 355563463). vm_cast_no_check (eq_refl (Some true)). Qed.
