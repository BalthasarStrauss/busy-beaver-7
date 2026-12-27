(* BSIM7_6574.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6574) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112765825851 ops=31561282 p=8 *)
Lemma bsim_6574_00 : halts (TM_from_str "1RB0LD_1LC0RF_1LE1LD_0LB0RG_0RF0LD_0RA1RD_1RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31561298). vm_cast_no_check (eq_refl (Some true)). Qed.
