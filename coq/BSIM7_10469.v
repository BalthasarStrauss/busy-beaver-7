(* BSIM7_10469.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10469) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=125600259315588 ops=44641745 p=12 *)
Lemma bsim_10469_00 : halts (TM_from_str "1RB0RA_1RC0RE_1RD0LC_0LE1RA_1LC0RF_0RG---_1LD0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44641761). vm_cast_no_check (eq_refl (Some true)). Qed.
