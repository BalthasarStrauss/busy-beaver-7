(* BSIM7_8444.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8444) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51082762189907 ops=39798501 p=12 *)
Lemma bsim_8444_00 : halts (TM_from_str "1RB0RF_0RC0LC_1LD1RA_1LE0LD_0RC0RB_1RG---_0RE1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39798517). vm_cast_no_check (eq_refl (Some true)). Qed.
