(* BSIM7_004.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=307395448 ops=8524736 p=12 *)
Lemma bsim_004_00 : ~ halts (TM_from_str "1RB1RG_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---_1RB1LA") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 8524752). vm_cast_no_check (eq_refl (Some false)). Qed.
