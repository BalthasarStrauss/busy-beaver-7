(* BSIM7_13438.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13438) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=231760364333346 ops=38038095 p=12 *)
Lemma bsim_13438_00 : halts (TM_from_str "1RB1LF_1RC0LG_1LD0RE_1LB1LD_---1RF_1RG0RA_1LD1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38038111). vm_cast_no_check (eq_refl (Some true)). Qed.
