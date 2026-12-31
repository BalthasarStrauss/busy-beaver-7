(* BSIM7_18212.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18212) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15919789232450 ops=22135641 p=9 *)
Lemma bsim_18212_00 : halts (TM_from_str "1RB0RF_1RC0LC_1LD1RE_1LB0LD_0RA0RD_1LG---_1RG1LE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22135657). vm_cast_no_check (eq_refl (Some true)). Qed.
