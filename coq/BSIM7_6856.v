(* BSIM7_6856.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6856) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51862662355 ops=27960104 p=12 *)
Lemma bsim_6856_00 : halts (TM_from_str "1RB1LF_1LC1RB_1LA1LD_1LC1RE_1RC0RD_0LG0RC_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27960120). vm_cast_no_check (eq_refl (Some true)). Qed.
