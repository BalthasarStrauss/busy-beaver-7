(* BSIM7_1825.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1825) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92284187575 ops=26595142 p=12 *)
Lemma bsim_1825_00 : halts (TM_from_str "1RB1RA_1LC0RC_---0LD_0LE0LF_1RE0RA_0RG1LB_1LF1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26595158). vm_cast_no_check (eq_refl (Some true)). Qed.
