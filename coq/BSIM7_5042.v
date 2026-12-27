(* BSIM7_5042.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5042) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63851496628980 ops=30718256 p=12 *)
Lemma bsim_5042_00 : halts (TM_from_str "1RB0LF_1LC0RB_0RD0LD_1LE1RB_1RB0LA_1LG---_0LG0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30718272). vm_cast_no_check (eq_refl (Some true)). Qed.
