(* BSIM7_8272.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8272) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=128703658881197 ops=38832986 p=12 *)
Lemma bsim_8272_00 : halts (TM_from_str "1RB1LA_0LC1LG_0LA1RD_1RE0RD_1RF0RG_0LA1RC_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38833002). vm_cast_no_check (eq_refl (Some true)). Qed.
