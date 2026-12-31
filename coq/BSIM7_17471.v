(* BSIM7_17471.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17471) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15919789232451 ops=22135642 p=9 *)
Lemma bsim_17471_00 : halts (TM_from_str "1RB1RF_1RC0LC_1LD1RE_1LB0LD_0RA0RD_1LF1RG_---1LE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22135658). vm_cast_no_check (eq_refl (Some true)). Qed.
