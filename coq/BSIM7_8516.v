(* BSIM7_8516.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8516) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=125799091008 ops=40276031 p=12 *)
Lemma bsim_8516_00 : halts (TM_from_str "1RB1RG_1RC0RC_0LD1LF_1RA1LE_1LD1LC_1RF0RA_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40276047). vm_cast_no_check (eq_refl (Some true)). Qed.
