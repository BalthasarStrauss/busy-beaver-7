(* BSIM7_1305.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1305) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14040865793349600 ops=309891391 p=12 *)
Lemma bsim_1305_00 : halts (TM_from_str "1RB0LA_1LC1RD_0RG1LA_1RF0RE_1LB0RC_1RA0RF_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 309891407). vm_cast_no_check (eq_refl (Some true)). Qed.
