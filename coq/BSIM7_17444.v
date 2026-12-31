(* BSIM7_17444.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17444) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73559446017377 ops=24471594 p=12 *)
Lemma bsim_17444_00 : halts (TM_from_str "1RB0LG_0RC---_0RD0RF_1RE1RA_1LE1LF_1RG0LA_0LA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24471610). vm_cast_no_check (eq_refl (Some true)). Qed.
