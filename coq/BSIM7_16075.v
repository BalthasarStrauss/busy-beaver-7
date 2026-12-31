(* BSIM7_16075.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16075) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71416396113 ops=20008647 p=12 *)
Lemma bsim_16075_00 : halts (TM_from_str "1RB0LE_0LC1RA_0RA1RD_1LE1RF_1LA0LD_0RG---_1RC1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20008663). vm_cast_no_check (eq_refl (Some true)). Qed.
