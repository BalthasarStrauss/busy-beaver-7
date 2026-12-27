(* BSIM7_1987.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1987) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81769922733824 ops=28708713 p=12 *)
Lemma bsim_1987_00 : halts (TM_from_str "1RB0LA_1LC1LF_---1RD_1RG1LE_1RG1LA_0RD1RF_1RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28708729). vm_cast_no_check (eq_refl (Some true)). Qed.
