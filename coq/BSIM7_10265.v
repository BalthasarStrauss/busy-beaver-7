(* BSIM7_10265.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10265) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4965047245055 ops=43890277 p=12 *)
Lemma bsim_10265_00 : halts (TM_from_str "1RB0RA_1LC0RE_0LD0LB_1RA0LF_1RA0LG_1LG---_0LB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43890293). vm_cast_no_check (eq_refl (Some true)). Qed.
