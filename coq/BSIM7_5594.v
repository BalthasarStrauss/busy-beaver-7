(* BSIM7_5594.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5594) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=147342992602 ops=29137737 p=12 *)
Lemma bsim_5594_00 : halts (TM_from_str "1RB0RG_1LC1RE_1LD1LB_1LE1LD_1RF0LF_1LD0RA_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29137753). vm_cast_no_check (eq_refl (Some true)). Qed.
