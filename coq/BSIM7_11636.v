(* BSIM7_11636.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11636) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91684715616 ops=42865226 p=12 *)
Lemma bsim_11636_00 : halts (TM_from_str "1RB1RD_1LC1LF_1RF0RA_1LE0LG_1LB1LD_0LB1RC_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42865242). vm_cast_no_check (eq_refl (Some true)). Qed.
