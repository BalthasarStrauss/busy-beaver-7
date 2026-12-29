(* BSIM7_6680.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6680) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=799557195230 ops=179818746 p=6 *)
Lemma bsim_6680_00 : halts (TM_from_str "1RB0RE_1RC0RA_1LD1RB_0RE0LD_0LC1RF_0RB1RG_1RA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 179818762). vm_cast_no_check (eq_refl (Some true)). Qed.
