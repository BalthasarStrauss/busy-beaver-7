(* BSIM7_4438.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4438) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=133903562890 ops=25993314 p=10 *)
Lemma bsim_4438_00 : halts (TM_from_str "1RB0LF_1RC0RA_1LD1LC_1LG1LE_0RG1LA_1RE---_0RA0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25993330). vm_cast_no_check (eq_refl (Some true)). Qed.
