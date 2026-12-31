(* BSIM7_18472.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18472) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117076173141824 ops=23403483 p=8 *)
Lemma bsim_18472_00 : halts (TM_from_str "1RB1RE_1RC0LA_1LD0RF_0LE1LD_1RA0LC_1RA1RG_---1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23403499). vm_cast_no_check (eq_refl (Some true)). Qed.
