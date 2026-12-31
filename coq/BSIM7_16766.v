(* BSIM7_16766.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16766) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69026713517288 ops=22995418 p=12 *)
Lemma bsim_16766_00 : halts (TM_from_str "1RB0RF_1LC1RE_1RE0LD_1RA0LC_1RA---_1RG0LC_0LA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22995434). vm_cast_no_check (eq_refl (Some true)). Qed.
