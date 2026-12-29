(* BSIM7_13435.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13435) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135635949982087 ops=37198208 p=7 *)
Lemma bsim_13435_00 : halts (TM_from_str "1RB---_1LC0LB_1RD1LB_0RA0RE_0RG0RF_0LD1RC_0LA1LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 37198224). vm_cast_no_check (eq_refl (Some true)). Qed.
