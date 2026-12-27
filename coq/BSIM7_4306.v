(* BSIM7_4306.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4306) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76593275324630 ops=24434813 p=12 *)
Lemma bsim_4306_00 : halts (TM_from_str "1RB1LD_1LB0RC_1RD1LA_1RE0LD_0RF1RF_1LG1RA_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24434829). vm_cast_no_check (eq_refl (Some true)). Qed.
