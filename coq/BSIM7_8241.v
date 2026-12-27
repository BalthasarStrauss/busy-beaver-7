(* BSIM7_8241.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8241) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106172852849680 ops=38576901 p=8 *)
Lemma bsim_8241_00 : halts (TM_from_str "1RB0LG_0RC---_1LD0RF_1LE1LG_0LA1LC_1RA0LA_0LE1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 38576917). vm_cast_no_check (eq_refl (Some true)). Qed.
