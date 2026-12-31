(* BSIM7_15841.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15841) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57753604724 ops=27621722 p=12 *)
Lemma bsim_15841_00 : halts (TM_from_str "1RB1RB_1RC0RA_1LD0RB_0LE0LC_1LF0LG_1LB0LE_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27621738). vm_cast_no_check (eq_refl (Some true)). Qed.
