(* BSIM7_13864.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13864) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23651446377848 ops=22854323 p=12 *)
Lemma bsim_13864_00 : halts (TM_from_str "1RB1RG_1RC0RE_1LD0RF_0LE1LD_1RA0LD_0RD1RB_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22854339). vm_cast_no_check (eq_refl (Some true)). Qed.
