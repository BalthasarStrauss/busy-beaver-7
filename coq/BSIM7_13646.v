(* BSIM7_13646.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13646) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176986983 ops=21075994 p=12 *)
Lemma bsim_13646_00 : halts (TM_from_str "1RB1LD_0LC1LE_1RC0RD_1LB1RD_0RA0LF_1LG0LC_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076010). vm_cast_no_check (eq_refl (Some true)). Qed.
