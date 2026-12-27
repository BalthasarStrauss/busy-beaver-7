(* BSIM7_10625.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10625) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105197840471 ops=31002132 p=12 *)
Lemma bsim_10625_00 : halts (TM_from_str "1RB0LD_1LC0LC_1LG1LD_0LE1RF_0RF1LB_1RD1RE_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31002148). vm_cast_no_check (eq_refl (Some true)). Qed.
