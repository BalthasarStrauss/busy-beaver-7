(* BSIM7_13775.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13775) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58479160042622 ops=21801090 p=12 *)
Lemma bsim_13775_00 : halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LF0LA_0LD1LG_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21801106). vm_cast_no_check (eq_refl (Some true)). Qed.
