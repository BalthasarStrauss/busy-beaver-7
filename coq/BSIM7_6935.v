(* BSIM7_6935.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6935) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89775546348700 ops=20671330 p=12 *)
Lemma bsim_6935_00 : halts (TM_from_str "1RB1RE_0RC1LD_1LA1LE_0LC1LB_1RF1LG_0LA0RF_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20671346). vm_cast_no_check (eq_refl (Some true)). Qed.
