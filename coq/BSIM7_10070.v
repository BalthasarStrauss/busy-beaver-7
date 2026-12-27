(* BSIM7_10070.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10070) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51246861026 ops=21594966 p=12 *)
Lemma bsim_10070_00 : halts (TM_from_str "1RB1LB_1LC1RE_1RG1LD_1LA0RF_---0RA_1RC0LG_1LB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21594982). vm_cast_no_check (eq_refl (Some true)). Qed.
