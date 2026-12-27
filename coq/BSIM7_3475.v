(* BSIM7_3475.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3475) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49396104784787 ops=21303348 p=12 *)
Lemma bsim_3475_00 : halts (TM_from_str "1RB0LD_0RC0RD_1LC0RA_1LE0RC_0LA1LF_0LG1LB_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21303364). vm_cast_no_check (eq_refl (Some true)). Qed.
