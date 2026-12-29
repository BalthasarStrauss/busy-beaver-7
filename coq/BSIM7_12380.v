(* BSIM7_12380.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12380) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110527792125214 ops=36312912 p=12 *)
Lemma bsim_12380_00 : halts (TM_from_str "1RB1LA_1RC1RE_1LD0LC_0RB0LC_1RF0RE_0LF1RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36312928). vm_cast_no_check (eq_refl (Some true)). Qed.
