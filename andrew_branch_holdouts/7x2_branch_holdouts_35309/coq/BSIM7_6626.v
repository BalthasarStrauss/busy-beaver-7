(* BSIM7_6626.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6626) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10600631921 ops=145753662 p=12 *)
Lemma bsim_6626_00 : halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA---_0LA1RF_0RB0RG_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 145753678). vm_cast_no_check (eq_refl (Some true)). Qed.
