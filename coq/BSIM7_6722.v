(* BSIM7_6722.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6722) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72337594339 ops=28434804 p=12 *)
Lemma bsim_6722_00 : halts (TM_from_str "1RB0RF_1LC1LF_---1RD_1LE0RE_1LA1LD_1LG1RA_1LB0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28434820). vm_cast_no_check (eq_refl (Some true)). Qed.
