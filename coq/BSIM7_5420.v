(* BSIM7_5420.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5420) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18683352821586 ops=29384061 p=12 *)
Lemma bsim_5420_00 : halts (TM_from_str "1RB0RF_1LC1RE_---0LD_1LA1LG_1RF1RF_1RB0LA_1RE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29384077). vm_cast_no_check (eq_refl (Some true)). Qed.
