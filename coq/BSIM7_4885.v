(* BSIM7_4885.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4885) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86512595822 ops=22478878 p=12 *)
Lemma bsim_4885_00 : halts (TM_from_str "1RB0RF_1LC1RD_1RE1LD_0LC1LF_0RA1LD_1RG0LC_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22478894). vm_cast_no_check (eq_refl (Some true)). Qed.
