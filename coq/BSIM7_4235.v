(* BSIM7_4235.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4235) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57943590956485 ops=30453879 p=12 *)
Lemma bsim_4235_00 : halts (TM_from_str "1RB0LE_0RC0RB_1LD0LF_0LA1LD_1RC0LG_0RA0LD_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30453895). vm_cast_no_check (eq_refl (Some true)). Qed.
