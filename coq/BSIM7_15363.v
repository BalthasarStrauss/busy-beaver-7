(* BSIM7_15363.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15363) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72247558587 ops=26433871 p=12 *)
Lemma bsim_15363_00 : halts (TM_from_str "1RB1LF_0RC1RB_0LD1RG_1LE1LB_---0LF_1LA0RD_0RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26433887). vm_cast_no_check (eq_refl (Some true)). Qed.
