(* BSIM7_11558.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11558) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12838592526684 ops=29720977 p=4 *)
Lemma bsim_11558_00 : halts (TM_from_str "1RB1LF_1RC0RA_0LD0RA_0LE1LE_1RB1LD_0RF0LG_1LA---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 29720993). vm_cast_no_check (eq_refl (Some true)). Qed.
