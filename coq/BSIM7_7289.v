(* BSIM7_7289.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7289) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=165948761812314 ops=30277096 p=12 *)
Lemma bsim_7289_00 : halts (TM_from_str "1RB0RA_0LC0LD_1LF1RD_1LE0LF_---0LB_1RG0RA_1RC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30277112). vm_cast_no_check (eq_refl (Some true)). Qed.
