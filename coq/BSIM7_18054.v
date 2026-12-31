(* BSIM7_18054.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18054) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14597350204649 ops=21213579 p=12 *)
Lemma bsim_18054_00 : halts (TM_from_str "1RB1LG_1RC0RB_1LD0RC_1LE0LC_0LF0RA_1LA0RC_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21213595). vm_cast_no_check (eq_refl (Some true)). Qed.
