(* BSIM7_12052.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12052) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134481588146028 ops=35243898 p=12 *)
Lemma bsim_12052_00 : halts (TM_from_str "1RB0LG_0RC1RE_1RD1LA_1LE0RD_0RF0LF_1LC1RD_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35243914). vm_cast_no_check (eq_refl (Some true)). Qed.
