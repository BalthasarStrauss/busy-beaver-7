(* BSIM7_10861.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10861) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97204408908471 ops=45634802 p=6 *)
Lemma bsim_10861_00 : halts (TM_from_str "1RB0RA_1LC1RG_0RE0LD_0LB0LE_0RA1RF_1RE---_1LA0LE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 45634818). vm_cast_no_check (eq_refl (Some true)). Qed.
