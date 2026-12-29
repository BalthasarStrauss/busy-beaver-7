(* BSIM7_4179.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4179) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109829380017 ops=47924441 p=6 *)
Lemma bsim_4179_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_0LE1LG_1LA0LF_1LE1LB_1LF---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 47924457). vm_cast_no_check (eq_refl (Some true)). Qed.
