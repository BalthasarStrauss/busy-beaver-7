(* BSIM7_7637.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7637) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54182481804 ops=26434207 p=12 *)
Lemma bsim_7637_00 : halts (TM_from_str "1RB0LG_1LC1RB_---1RD_0RE1RE_0LF1LG_0RA1LA_1LE0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26434223). vm_cast_no_check (eq_refl (Some true)). Qed.
