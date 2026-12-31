(* BSIM7_16652.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16652) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1990556812813 ops=22650980 p=9 *)
Lemma bsim_16652_00 : halts (TM_from_str "1RB0LF_0RC0RG_1LD1LA_0LE1LE_0RA1LF_0LC---_0RD1RC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22650996). vm_cast_no_check (eq_refl (Some true)). Qed.
