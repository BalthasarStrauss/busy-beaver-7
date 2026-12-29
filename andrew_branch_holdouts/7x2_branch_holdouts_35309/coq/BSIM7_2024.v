(* BSIM7_2024.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2024) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3192628800719 ops=8182042 p=12 *)
Lemma bsim_2024_00 : halts (TM_from_str "1RB0RG_1RC0LG_1LD0RE_0RE1LE_0LF1RF_0RA0LD_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 8182058). vm_cast_no_check (eq_refl (Some true)). Qed.
