(* BSIM7_9729.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9729) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16458803505561 ops=42714632 p=12 *)
Lemma bsim_9729_00 : halts (TM_from_str "1RB0LA_1LC1RD_1LG1LD_1LE0RD_1LF0LC_1LA1RA_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42714648). vm_cast_no_check (eq_refl (Some true)). Qed.
