(* BSIM7_12767.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12767) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59719339626081 ops=20286929 p=12 *)
Lemma bsim_12767_00 : halts (TM_from_str "1RB1RF_1RC0LB_0RD1RE_1LD1LB_0RG0RF_1LE1RA_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20286945). vm_cast_no_check (eq_refl (Some true)). Qed.
