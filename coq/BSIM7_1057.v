(* BSIM7_1057.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1057) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=288330295359 ops=94289330 p=12 *)
Lemma bsim_1057_00 : halts (TM_from_str "1RB1LE_0RC0RF_0LD1RE_1RE1LC_1LA0RD_0RG0RA_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 94289346). vm_cast_no_check (eq_refl (Some true)). Qed.
