(* BSIM7_3391.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3391) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91053983121976 ops=38876069 p=12 *)
Lemma bsim_3391_00 : halts (TM_from_str "1RB1RA_1LC0RA_0LG1LD_1LE0LB_0LF1LF_1RD0LA_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38876085). vm_cast_no_check (eq_refl (Some true)). Qed.
