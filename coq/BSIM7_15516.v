(* BSIM7_15516.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15516) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106920205269132 ops=26669690 p=12 *)
Lemma bsim_15516_00 : halts (TM_from_str "1RB1LD_0RC1LG_1LD0RB_0LE0LA_1RC0LF_0RB0LB_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26669706). vm_cast_no_check (eq_refl (Some true)). Qed.
