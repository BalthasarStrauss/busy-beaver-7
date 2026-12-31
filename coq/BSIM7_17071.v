(* BSIM7_17071.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17071) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67053468673258 ops=22000216 p=7 *)
Lemma bsim_17071_00 : halts (TM_from_str "1RB0LF_1LC0RD_0LA1LA_1LE0RE_1LA1LG_0LB1RD_0RD---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22000232). vm_cast_no_check (eq_refl (Some true)). Qed.
