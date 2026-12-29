(* BSIM7_2739.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2739) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62495902887606 ops=21837747 p=12 *)
Lemma bsim_2739_00 : halts (TM_from_str "1RB1RD_1RC0LD_0LA0RC_1LE---_1LB0LF_0LG1LF_1LE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21837763). vm_cast_no_check (eq_refl (Some true)). Qed.
