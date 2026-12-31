(* BSIM7_17393.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17393) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98791605076629 ops=21150354 p=9 *)
Lemma bsim_17393_00 : halts (TM_from_str "1RB1LA_1RC1LC_1RD0LC_0RE---_1RF0RA_1LG1RE_0RC1LF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21150370). vm_cast_no_check (eq_refl (Some true)). Qed.
