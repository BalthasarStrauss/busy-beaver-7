(* BSIM7_9459.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9459) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737681305654 ops=42501343 p=12 *)
Lemma bsim_9459_00 : halts (TM_from_str "1RB0RD_1LC1RB_1RD0LB_1LF1RE_1RF0RA_0LG1LD_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42501359). vm_cast_no_check (eq_refl (Some true)). Qed.
