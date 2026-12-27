(* BSIM7_2762.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2762) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74913196622414 ops=32321253 p=11 *)
Lemma bsim_2762_00 : halts (TM_from_str "1RB0LA_1RC---_0RD0RC_0RE0LA_1LE1LF_1LC0LG_1LD1LA") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 32321269). vm_cast_no_check (eq_refl (Some true)). Qed.
