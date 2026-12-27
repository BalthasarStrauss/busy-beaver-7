(* BSIM7_8276.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8276) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24357282444 ops=38869442 p=8 *)
Lemma bsim_8276_00 : halts (TM_from_str "1RB0RF_1RC1LG_0RD0RC_1RE1RG_0LA1RA_1LA---_0LE0LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 38869458). vm_cast_no_check (eq_refl (Some true)). Qed.
