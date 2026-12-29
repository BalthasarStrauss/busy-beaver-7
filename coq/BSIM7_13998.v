(* BSIM7_13998.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13998) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=261920929996 ops=23322665 p=12 *)
Lemma bsim_13998_00 : halts (TM_from_str "1RB0RA_1LC0LE_1RE0LD_1LA1RG_1LB0RF_1RE0RD_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23322681). vm_cast_no_check (eq_refl (Some true)). Qed.
