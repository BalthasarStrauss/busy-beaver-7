(* BSIM7_2341.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2341) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10709769458 ops=14126263 p=8 *)
Lemma bsim_2341_00 : halts (TM_from_str "1RB1LD_1RC0RG_1LA1LE_0LA0LB_---0RF_0RE0RA_1RF0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 14126279). vm_cast_no_check (eq_refl (Some true)). Qed.
