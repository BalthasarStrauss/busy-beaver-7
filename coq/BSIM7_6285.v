(* BSIM7_6285.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6285) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39150505417768 ops=24757438 p=4 *)
Lemma bsim_6285_00 : halts (TM_from_str "1RB1LE_1LC1LE_---1LD_1RE0LG_0RC0RF_1RB1RF_0LA1LB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 24757454). vm_cast_no_check (eq_refl (Some true)). Qed.
