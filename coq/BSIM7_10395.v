(* BSIM7_10395.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10395) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=189101285268966 ops=44382130 p=12 *)
Lemma bsim_10395_00 : halts (TM_from_str "1RB1RF_1LC0RA_1RA0LD_0RE0LG_1LB1LA_0RD1RA_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44382146). vm_cast_no_check (eq_refl (Some true)). Qed.
