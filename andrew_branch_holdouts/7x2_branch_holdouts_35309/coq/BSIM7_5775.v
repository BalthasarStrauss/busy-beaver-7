(* BSIM7_5775.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5775) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148100369808 ops=88783930 p=9 *)
Lemma bsim_5775_00 : halts (TM_from_str "1RB1LA_1LA0LC_---0RD_1LE0RG_1LF1RE_1RD0LA_0LC0RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783946). vm_cast_no_check (eq_refl (Some true)). Qed.
