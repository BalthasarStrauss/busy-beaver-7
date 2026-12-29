(* BSIM7_12011.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12011) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4241471960903 ops=29963270 p=8 *)
Lemma bsim_12011_00 : halts (TM_from_str "1RB---_1LC0LF_0RD1LB_1LE0RE_1RD1RC_1LG0LA_0RG0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29963286). vm_cast_no_check (eq_refl (Some true)). Qed.
