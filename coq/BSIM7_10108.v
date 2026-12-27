(* BSIM7_10108.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10108) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101258178069912 ops=27349408 p=12 *)
Lemma bsim_10108_00 : halts (TM_from_str "1RB0RF_0RC0RD_1LD1LF_1LE1RE_1RA0LE_1RB0RG_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27349424). vm_cast_no_check (eq_refl (Some true)). Qed.
