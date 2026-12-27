(* BSIM7_9322.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9322) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75346473377649 ops=41764804 p=12 *)
Lemma bsim_9322_00 : halts (TM_from_str "1RB0LG_0RC0RB_1RD1RB_0LE1LD_1LF1LC_1RC0LA_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41764820). vm_cast_no_check (eq_refl (Some true)). Qed.
