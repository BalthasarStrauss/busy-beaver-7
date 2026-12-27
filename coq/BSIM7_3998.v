(* BSIM7_3998.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3998) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=284262385770076 ops=33328632 p=12 *)
Lemma bsim_3998_00 : halts (TM_from_str "1RB0RF_1LC1LD_0RA0LC_1RE1LD_0RG1RA_1LB0RD_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33328648). vm_cast_no_check (eq_refl (Some true)). Qed.
