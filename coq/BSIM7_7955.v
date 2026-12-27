(* BSIM7_7955.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7955) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63637553830446 ops=34737663 p=12 *)
Lemma bsim_7955_00 : halts (TM_from_str "1RB0LD_0LC0RB_1RA1LC_1LG1LE_0LF1LC_0RA1LA_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34737679). vm_cast_no_check (eq_refl (Some true)). Qed.
