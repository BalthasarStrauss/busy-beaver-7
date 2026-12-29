(* BSIM7_12686.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12686) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9582556008315 ops=28788104 p=8 *)
Lemma bsim_12686_00 : halts (TM_from_str "1RB0RF_1RC0RB_0RD0RA_1LE1LB_1LA0LE_0RG0LD_---0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28788120). vm_cast_no_check (eq_refl (Some true)). Qed.
