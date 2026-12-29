(* BSIM7_13367.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13367) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21419287908703 ops=27718696 p=10 *)
Lemma bsim_13367_00 : halts (TM_from_str "1RB1LB_1RC0LB_1LA1RD_---0RE_0RF1RE_1RA0RG_1RE0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27718712). vm_cast_no_check (eq_refl (Some true)). Qed.
