(* BSIM7_8959.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8959) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42753220060186 ops=41202552 p=12 *)
Lemma bsim_8959_00 : halts (TM_from_str "1RB0RD_1RC0RA_1LD1LC_1RE0LC_1RG1RF_1LF1RA_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41202568). vm_cast_no_check (eq_refl (Some true)). Qed.
