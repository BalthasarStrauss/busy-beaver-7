(* BSIM7_2791.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2791) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37015290695345 ops=35026008 p=10 *)
Lemma bsim_2791_00 : halts (TM_from_str "1RB0RD_0RC0LD_1RD1RE_1LB1LF_1RA1RF_0LB1RG_---0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35026024). vm_cast_no_check (eq_refl (Some true)). Qed.
