(* BSIM7_7638.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7638) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74209635540116 ops=26492386 p=12 *)
Lemma bsim_7638_00 : halts (TM_from_str "1RB---_1RC0LC_1LD0RA_0LE0RB_1LB1LF_1LA0LG_0LD0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26492402). vm_cast_no_check (eq_refl (Some true)). Qed.
