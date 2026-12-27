(* BSIM7_6996.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6996) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9946480753523 ops=29454042 p=10 *)
Lemma bsim_6996_00 : halts (TM_from_str "1RB---_1RC0LG_1LD1RB_1RE0RD_1LF1RA_0RE0LG_0LE0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29454058). vm_cast_no_check (eq_refl (Some true)). Qed.
