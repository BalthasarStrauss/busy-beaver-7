(* BSIM7_18822.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18822) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9118436039499 ops=25085690 p=12 *)
Lemma bsim_18822_00 : halts (TM_from_str "1RB0LE_0RC1RE_1RD---_1LD1RE_1RF0LA_1RG1RA_0RD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25085706). vm_cast_no_check (eq_refl (Some true)). Qed.
