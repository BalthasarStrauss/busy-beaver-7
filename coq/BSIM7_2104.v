(* BSIM7_2104.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2104) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83130638098436 ops=29882039 p=12 *)
Lemma bsim_2104_00 : halts (TM_from_str "1RB---_1LC1LG_1LF0RD_1RE1RE_1LF0RE_1RC1LA_1LE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29882055). vm_cast_no_check (eq_refl (Some true)). Qed.
