(* BSIM7_1384.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1384) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36555648066 ops=23202521 p=12 *)
Lemma bsim_1384_00 : halts (TM_from_str "1RB1LG_0RC1LG_1RD0RA_0LE---_1LG1LF_1LE0LB_0LA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23202537). vm_cast_no_check (eq_refl (Some true)). Qed.
