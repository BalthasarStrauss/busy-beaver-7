(* BSIM7_17295.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17295) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69787601833 ops=24262249 p=9 *)
Lemma bsim_17295_00 : halts (TM_from_str "1RB0LA_1RC1LF_0RD1RA_1LE1RD_1LA1RF_---0RG_1RE0RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24262265). vm_cast_no_check (eq_refl (Some true)). Qed.
