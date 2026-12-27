(* BSIM7_8626.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8626) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79672578464933 ops=34113024 p=7 *)
Lemma bsim_8626_00 : halts (TM_from_str "1RB0RC_0LA1LE_1RD---_1LB0RF_0LA1RG_0RE1RC_1RD0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34113040). vm_cast_no_check (eq_refl (Some true)). Qed.
