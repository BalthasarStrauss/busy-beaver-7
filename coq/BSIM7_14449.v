(* BSIM7_14449.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14449) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18998472732577 ops=23532672 p=11 *)
Lemma bsim_14449_00 : halts (TM_from_str "1RB1LD_1RC1RB_0LA0RB_1LG0LE_1LF1LE_1LC0LF_---1RD") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 23532688). vm_cast_no_check (eq_refl (Some true)). Qed.
