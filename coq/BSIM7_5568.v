(* BSIM7_5568.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5568) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92132985017 ops=25630262 p=12 *)
Lemma bsim_5568_00 : halts (TM_from_str "1RB0LE_1RC0RE_1LD0RF_0RB1LD_1RC1LF_1RG1LA_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25630278). vm_cast_no_check (eq_refl (Some true)). Qed.
