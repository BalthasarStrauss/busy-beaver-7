(* BSIM7_15911.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15911) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=111606339510157 ops=27674317 p=12 *)
Lemma bsim_15911_00 : halts (TM_from_str "1RB0RG_1LC0RD_1RE0LD_1LC0LD_---1RF_0RA1RG_0RB0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27674333). vm_cast_no_check (eq_refl (Some true)). Qed.
