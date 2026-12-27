(* BSIM7_2450.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2450) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50304567870792 ops=33847993 p=12 *)
Lemma bsim_2450_00 : halts (TM_from_str "1RB0RD_1RC1RE_0LD1LC_1RA1LC_1RF0LA_---1RG_0RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33848009). vm_cast_no_check (eq_refl (Some true)). Qed.
