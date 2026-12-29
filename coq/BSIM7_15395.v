(* BSIM7_15395.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15395) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15227627709120 ops=22424721 p=9 *)
Lemma bsim_15395_00 : halts (TM_from_str "1RB0LG_0LB1LC_1LD0RD_1RE1LF_1RC0RE_0LA0LE_0RE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22424737). vm_cast_no_check (eq_refl (Some true)). Qed.
