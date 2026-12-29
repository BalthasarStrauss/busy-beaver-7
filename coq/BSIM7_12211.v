(* BSIM7_12211.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12211) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=249870310386 ops=38288890 p=12 *)
Lemma bsim_12211_00 : halts (TM_from_str "1RB1RF_1LC---_1LF0LD_0LE1LC_1RE0RA_1LD1RG_0RC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38288906). vm_cast_no_check (eq_refl (Some true)). Qed.
