(* BSIM7_3766.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3766) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46419329826 ops=34241035 p=10 *)
Lemma bsim_3766_00 : halts (TM_from_str "1RB1RD_1LC0LF_0LG1RA_0RE1RE_1LB0RC_1LE0LF_1RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34241051). vm_cast_no_check (eq_refl (Some true)). Qed.
