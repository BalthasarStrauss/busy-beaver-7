(* BSIM7_5165.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5165) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40292754067897 ops=30679377 p=12 *)
Lemma bsim_5165_00 : halts (TM_from_str "1RB0LE_1LC1RC_1RD1LD_1LA0RB_1LF1RD_0LD1LG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30679393). vm_cast_no_check (eq_refl (Some true)). Qed.
