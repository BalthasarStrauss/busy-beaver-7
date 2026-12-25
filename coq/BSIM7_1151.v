(* BSIM7_1151.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1151) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16611956322710 ops=22424721 p=9 *)
Lemma bsim_1151_00 : halts (TM_from_str "1RB1LG_0LB1LC_1LD0RD_1RE1LF_1RC0RE_0LA0LE_1RF---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22424737). vm_cast_no_check (eq_refl (Some true)). Qed.
