(* BSIM7_18119.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18119) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43774418239 ops=21131170 p=12 *)
Lemma bsim_18119_00 : halts (TM_from_str "1RB1LC_0RC0RD_1LA0LB_1LE1RD_1RA0LF_---0LG_1RE1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21131186). vm_cast_no_check (eq_refl (Some true)). Qed.
