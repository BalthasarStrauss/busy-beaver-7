(* BSIM7_4129.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4129) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131616630266546 ops=44488978 p=7 *)
Lemma bsim_4129_00 : halts (TM_from_str "1RB1LF_1RC1RB_1LD0RB_0LA1RE_---0LF_1RD1LG_1LF0LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 44488994). vm_cast_no_check (eq_refl (Some true)). Qed.
