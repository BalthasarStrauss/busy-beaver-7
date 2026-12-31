(* BSIM7_15689.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15689) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43084570638705 ops=27117375 p=12 *)
Lemma bsim_15689_00 : halts (TM_from_str "1RB0LD_1RC0LA_1LB1RA_1RE1LA_1RF0RF_0RB1RG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27117391). vm_cast_no_check (eq_refl (Some true)). Qed.
