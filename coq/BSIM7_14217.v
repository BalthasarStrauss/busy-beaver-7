(* BSIM7_14217.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14217) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96104919102133 ops=24729177 p=12 *)
Lemma bsim_14217_00 : halts (TM_from_str "1RB1LD_1RC1RG_1RD0RF_1RE0LD_1LA0RA_1RA1RE_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24729193). vm_cast_no_check (eq_refl (Some true)). Qed.
