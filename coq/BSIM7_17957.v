(* BSIM7_17957.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17957) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7911909272150 ops=23374372 p=12 *)
Lemma bsim_17957_00 : halts (TM_from_str "1RB0RD_0RC1RF_1RD1LD_1LE1RG_1RF0LD_0RA0RB_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23374388). vm_cast_no_check (eq_refl (Some true)). Qed.
