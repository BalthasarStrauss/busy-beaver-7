(* BSIM7_5218.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5218) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15234868225854 ops=23104316 p=12 *)
Lemma bsim_5218_00 : halts (TM_from_str "1RB1RG_1RC0RE_0RD0LD_1RE1RA_1LC1LF_0LE0LF_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23104332). vm_cast_no_check (eq_refl (Some true)). Qed.
