(* BSIM7_7579.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7579) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10069888101103888 ops=396015786 p=12 *)
Lemma bsim_7579_00 : halts (TM_from_str "1RB1LC_1RC0RB_0LD0LE_1LA0RE_1LF0RD_0LD1LG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 396015802). vm_cast_no_check (eq_refl (Some true)). Qed.
