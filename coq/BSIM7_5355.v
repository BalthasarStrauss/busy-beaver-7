(* BSIM7_5355.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5355) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41974138020368 ops=21124041 p=9 *)
Lemma bsim_5355_00 : halts (TM_from_str "1RB1LE_1RC0LF_0LD0RD_1RB1RE_1RF0RG_1LA1LB_---0LC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21124057). vm_cast_no_check (eq_refl (Some true)). Qed.
