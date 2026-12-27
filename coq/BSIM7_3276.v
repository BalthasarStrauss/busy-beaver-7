(* BSIM7_3276.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3276) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=439804808399373 ops=34775077 p=12 *)
Lemma bsim_3276_00 : halts (TM_from_str "1RB0LA_1RC1RE_1LD0LE_---1LA_0RB0RF_1RG0RC_1RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34775093). vm_cast_no_check (eq_refl (Some true)). Qed.
