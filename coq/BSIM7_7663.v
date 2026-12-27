(* BSIM7_7663.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7663) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55503056197249 ops=27203558 p=12 *)
Lemma bsim_7663_00 : halts (TM_from_str "1RB1LA_1LC0LB_1RE1LD_1RC0LD_1RA0RF_1RG0RF_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27203574). vm_cast_no_check (eq_refl (Some true)). Qed.
