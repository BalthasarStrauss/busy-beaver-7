(* BSIM7_2228.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2228) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18906776777657 ops=31354936 p=8 *)
Lemma bsim_2228_00 : halts (TM_from_str "1RB0LC_0RC1RD_1LA1LC_1RC0RE_0RC1RF_1RG0RD_---1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31354952). vm_cast_no_check (eq_refl (Some true)). Qed.
