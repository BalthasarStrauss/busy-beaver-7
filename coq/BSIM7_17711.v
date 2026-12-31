(* BSIM7_17711.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17711) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22292473622515 ops=21082877 p=12 *)
Lemma bsim_17711_00 : halts (TM_from_str "1RB---_0RC0LF_1RD0LA_0RE0RG_1RF1LF_1LB0LF_0LA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21082893). vm_cast_no_check (eq_refl (Some true)). Qed.
