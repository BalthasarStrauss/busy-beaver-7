(* BSIM7_3228.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3228) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48630278453034 ops=26716927 p=12 *)
Lemma bsim_3228_00 : halts (TM_from_str "1RB0LA_0RC0RE_0LD1RE_1LA1RF_1RD0RC_0RB0RG_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26716943). vm_cast_no_check (eq_refl (Some true)). Qed.
