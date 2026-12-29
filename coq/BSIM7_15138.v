(* BSIM7_15138.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15138) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32104995185121 ops=23657648 p=10 *)
Lemma bsim_15138_00 : halts (TM_from_str "1RB1RG_1RC0LF_1RD0RA_1LE1LD_1RB0LD_---1RA_0RF0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23657664). vm_cast_no_check (eq_refl (Some true)). Qed.
