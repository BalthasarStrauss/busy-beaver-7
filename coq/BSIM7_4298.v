(* BSIM7_4298.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4298) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67034852822 ops=24085077 p=12 *)
Lemma bsim_4298_00 : halts (TM_from_str "1RB1RA_1LC1RD_1LD1LB_1LE0LF_1RA0RD_1LG0RA_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24085093). vm_cast_no_check (eq_refl (Some true)). Qed.
