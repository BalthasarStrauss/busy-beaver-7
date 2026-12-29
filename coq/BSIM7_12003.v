(* BSIM7_12003.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12003) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54518943003067 ops=28875815 p=12 *)
Lemma bsim_12003_00 : halts (TM_from_str "1RB1LG_1RC0LB_1LD1RE_1RA1LB_0RF1RF_0RD0RC_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28875831). vm_cast_no_check (eq_refl (Some true)). Qed.
