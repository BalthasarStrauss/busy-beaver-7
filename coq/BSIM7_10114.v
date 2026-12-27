(* BSIM7_10114.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10114) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86856318845 ops=28659103 p=12 *)
Lemma bsim_10114_00 : halts (TM_from_str "1RB1RE_0RC1LG_1LD0LD_1RA0RA_1LF0LB_---1LE_0LB1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28659119). vm_cast_no_check (eq_refl (Some true)). Qed.
