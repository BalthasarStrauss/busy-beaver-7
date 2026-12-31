(* BSIM7_18823.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18823) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29925938612972 ops=25091847 p=10 *)
Lemma bsim_18823_00 : halts (TM_from_str "1RB1LD_1RC1RA_0LA0RB_1LE0LA_---0LF_0LA0LG_1LB1RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25091863). vm_cast_no_check (eq_refl (Some true)). Qed.
