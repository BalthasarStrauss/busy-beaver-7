(* BSIM7_17516.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17516) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63976245570280 ops=24665866 p=10 *)
Lemma bsim_17516_00 : halts (TM_from_str "1RB0RD_1RC0LB_1LD0RF_0RG1RE_0RB1LF_1RA1LB_---1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24665882). vm_cast_no_check (eq_refl (Some true)). Qed.
