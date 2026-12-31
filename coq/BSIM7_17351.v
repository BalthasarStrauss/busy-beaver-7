(* BSIM7_17351.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17351) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79439887438225 ops=23675138 p=12 *)
Lemma bsim_17351_00 : halts (TM_from_str "1RB0RD_1LC0RG_0LF1RD_0RE1LD_---0LB_1RA0RG_1RB0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23675154). vm_cast_no_check (eq_refl (Some true)). Qed.
