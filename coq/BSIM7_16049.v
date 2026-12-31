(* BSIM7_16049.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16049) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43186827966 ops=21076229 p=12 *)
Lemma bsim_16049_00 : halts (TM_from_str "1RB0RF_1LC1RA_1RF1RD_---0LE_1RB1LE_0RD0RG_1LG1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076245). vm_cast_no_check (eq_refl (Some true)). Qed.
