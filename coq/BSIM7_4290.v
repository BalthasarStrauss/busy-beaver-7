(* BSIM7_4290.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4290) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55385016548971 ops=23322181 p=12 *)
Lemma bsim_4290_00 : halts (TM_from_str "1RB1RE_1RC0LB_1RD0RA_1LA---_0LG1RF_1LG0RF_0LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23322197). vm_cast_no_check (eq_refl (Some true)). Qed.
