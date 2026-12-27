(* BSIM7_2794.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2794) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=204929365218374 ops=35073039 p=12 *)
Lemma bsim_2794_00 : halts (TM_from_str "1RB0RA_0RC0RA_1RD---_1LE0LC_1LF0LD_0LG1LD_1LA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35073055). vm_cast_no_check (eq_refl (Some true)). Qed.
