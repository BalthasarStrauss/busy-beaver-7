(* BSIM7_17526.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17526) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39150505417842 ops=24757438 p=4 *)
Lemma bsim_17526_00 : halts (TM_from_str "1RB1LE_1LC1LE_---1LD_0RB0LG_1RE0RF_1RB1RF_0LA1LB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 24757454). vm_cast_no_check (eq_refl (Some true)). Qed.
