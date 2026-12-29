(* BSIM7_15103.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15103) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54201586323 ops=26169007 p=12 *)
Lemma bsim_15103_00 : halts (TM_from_str "1RB1LA_1LC1RE_1RD1LD_1RA0RG_0RA0LF_0RC1LE_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26169023). vm_cast_no_check (eq_refl (Some true)). Qed.
