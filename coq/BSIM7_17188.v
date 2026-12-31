(* BSIM7_17188.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17188) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39410985983 ops=23996346 p=12 *)
Lemma bsim_17188_00 : halts (TM_from_str "1RB1RF_0LC0LF_---1LD_1RE0LA_1LB1RD_0RG1LD_1LE1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23996362). vm_cast_no_check (eq_refl (Some true)). Qed.
