(* BSIM7_13248.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13248) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31714932795381 ops=38094699 p=12 *)
Lemma bsim_13248_00 : halts (TM_from_str "1RB0RD_0RC0RF_0LD1RF_1RE1LC_0LF0RA_1RG1LF_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38094715). vm_cast_no_check (eq_refl (Some true)). Qed.
