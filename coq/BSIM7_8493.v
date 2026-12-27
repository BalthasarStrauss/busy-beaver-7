(* BSIM7_8493.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8493) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135408704549194 ops=40139224 p=12 *)
Lemma bsim_8493_00 : halts (TM_from_str "1RB---_1RC0RG_1LD1RF_1LE0LD_1RC0LD_1RG1RA_0RB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40139240). vm_cast_no_check (eq_refl (Some true)). Qed.
