(* BSIM7_8906.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8906) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4378204037375 ops=41002410 p=12 *)
Lemma bsim_8906_00 : halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RA1RE_0LB1LC_1LG1RA_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41002426). vm_cast_no_check (eq_refl (Some true)). Qed.
