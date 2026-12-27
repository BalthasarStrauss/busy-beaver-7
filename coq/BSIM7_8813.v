(* BSIM7_8813.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8813) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127523159243267 ops=40666347 p=12 *)
Lemma bsim_8813_00 : halts (TM_from_str "1RB---_1RC0RE_0LD1RF_0LE1LD_1RA0LD_0RG0LG_0RD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40666363). vm_cast_no_check (eq_refl (Some true)). Qed.
