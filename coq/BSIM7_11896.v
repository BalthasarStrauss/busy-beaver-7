(* BSIM7_11896.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11896) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63639328873562 ops=33180798 p=12 *)
Lemma bsim_11896_00 : halts (TM_from_str "1RB0LF_1LC0RA_1RE1RD_1LD0RB_0RF0RC_1LG---_1LB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33180814). vm_cast_no_check (eq_refl (Some true)). Qed.
