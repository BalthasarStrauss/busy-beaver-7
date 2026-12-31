(* BSIM7_16485.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16485) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67053468673257 ops=22000203 p=7 *)
Lemma bsim_16485_00 : halts (TM_from_str "1RB0LB_1RC1RF_1LD0RE_1RG0LA_0RD1LA_0LA---_0RC1RC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22000219). vm_cast_no_check (eq_refl (Some true)). Qed.
