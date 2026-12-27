(* BSIM7_6926.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6926) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=136690565884204 ops=38254645 p=12 *)
Lemma bsim_6926_00 : halts (TM_from_str "1RB0RB_1LC1RA_0LD1LC_1LE0RC_1LF0LG_0RA1LA_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38254661). vm_cast_no_check (eq_refl (Some true)). Qed.
