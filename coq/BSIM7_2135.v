(* BSIM7_2135.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2135) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58773937326699 ops=30254034 p=12 *)
Lemma bsim_2135_00 : halts (TM_from_str "1RB0RA_0RC0RA_0LD0LG_1LE0RF_1RA0LF_0RF1LG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30254050). vm_cast_no_check (eq_refl (Some true)). Qed.
