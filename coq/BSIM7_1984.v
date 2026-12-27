(* BSIM7_1984.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1984) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21337018626750 ops=28698949 p=12 *)
Lemma bsim_1984_00 : halts (TM_from_str "1RB0RB_1RC0RG_1RD0RA_1LE1RA_0RC1LF_0LD0LF_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28698965). vm_cast_no_check (eq_refl (Some true)). Qed.
