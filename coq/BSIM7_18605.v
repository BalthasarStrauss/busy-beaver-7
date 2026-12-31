(* BSIM7_18605.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18605) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10486130078940 ops=23818619 p=12 *)
Lemma bsim_18605_00 : halts (TM_from_str "1RB0LA_0LC0RC_1RE1LD_0RD1LA_1RF1RG_0LA1LD_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23818635). vm_cast_no_check (eq_refl (Some true)). Qed.
