(* BSIM7_5425.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5425) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=398606730141914 ops=30168468 p=12 *)
Lemma bsim_5425_00 : halts (TM_from_str "1RB1LB_1LC1LA_1RG1RD_1LE0RD_1LF0RC_0LE1LB_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30168484). vm_cast_no_check (eq_refl (Some true)). Qed.
