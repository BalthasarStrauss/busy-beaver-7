(* BSIM7_12046.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12046) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51634231396283 ops=34221425 p=9 *)
Lemma bsim_12046_00 : halts (TM_from_str "1RB1RG_1RC0RA_1RD0RA_0LE0RE_1LB0LF_1LD0RD_1LE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 34221441). vm_cast_no_check (eq_refl (Some true)). Qed.
