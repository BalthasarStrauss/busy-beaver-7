(* BSIM7_1474.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1474) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12302647870343 ops=23962077 p=12 *)
Lemma bsim_1474_00 : halts (TM_from_str "1RB0LA_1RC1RB_1LD1RE_1LA1LA_---0RF_0RG1RG_0RC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23962093). vm_cast_no_check (eq_refl (Some true)). Qed.
