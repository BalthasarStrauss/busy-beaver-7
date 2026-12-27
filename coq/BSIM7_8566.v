(* BSIM7_8566.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8566) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54214478245 ops=26169007 p=12 *)
Lemma bsim_8566_00 : halts (TM_from_str "1RB1LC_1LB1LA_1RD1RB_1RG1RE_0RA0LF_0RD1LE_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26169023). vm_cast_no_check (eq_refl (Some true)). Qed.
