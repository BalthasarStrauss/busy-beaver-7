(* BSIM7_9027.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9027) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=241985203411200 ops=41397406 p=10 *)
Lemma bsim_9027_00 : halts (TM_from_str "1RB1LD_1RC0RF_1RD1LA_1RE0LD_1LA0RA_0RG1RB_0RB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 41397422). vm_cast_no_check (eq_refl (Some true)). Qed.
