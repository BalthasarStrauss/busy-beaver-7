(* BSIM7_2576.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2576) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15553826721953 ops=26221811 p=12 *)
Lemma bsim_2576_00 : halts (TM_from_str "1RB0RE_0LC1LF_1LD1LB_1RA0LF_1RA1RF_1RG1LC_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26221827). vm_cast_no_check (eq_refl (Some true)). Qed.
