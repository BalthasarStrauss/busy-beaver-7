(* BSIM7_10938.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10938) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139089624185 ops=46210334 p=10 *)
Lemma bsim_10938_00 : halts (TM_from_str "1RB1RF_0RC0LD_1RD1RE_1LB0LG_1RA1RC_1LG1LE_---0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 46210350). vm_cast_no_check (eq_refl (Some true)). Qed.
