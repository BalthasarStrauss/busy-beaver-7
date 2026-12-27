(* BSIM7_11224.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11224) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65685805609 ops=46609031 p=9 *)
Lemma bsim_11224_00 : halts (TM_from_str "1RB1LD_1RC0RE_1LA1LF_1LC0LC_0RD0RF_1LD0RG_---1RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 46609047). vm_cast_no_check (eq_refl (Some true)). Qed.
