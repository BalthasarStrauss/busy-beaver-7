(* BSIM7_12979.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12979) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79439887438225 ops=23675138 p=12 *)
Lemma bsim_12979_00 : halts (TM_from_str "1RB0RF_1LC0RA_0LF1RD_0RE1LD_---0LB_1RG0RA_1RF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23675154). vm_cast_no_check (eq_refl (Some true)). Qed.
