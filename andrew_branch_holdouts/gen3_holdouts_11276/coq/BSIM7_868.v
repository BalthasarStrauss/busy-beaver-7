(* BSIM7_868.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 868) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53320799932204 ops=35085228 p=12 *)
Lemma bsim_868_00 : halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF1RG_1RF0RA_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35085244). vm_cast_no_check (eq_refl (Some true)). Qed.
