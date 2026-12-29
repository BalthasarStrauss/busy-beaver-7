(* BSIM7_2023.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2023) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3192626354067 ops=8182042 p=12 *)
Lemma bsim_2023_00 : halts (TM_from_str "1RB0RG_1RC0LG_1LD0RE_0RA1LE_0LF1RF_0RA0LD_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 8182058). vm_cast_no_check (eq_refl (Some true)). Qed.
