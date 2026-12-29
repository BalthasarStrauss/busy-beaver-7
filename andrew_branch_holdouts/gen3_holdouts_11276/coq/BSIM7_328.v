(* BSIM7_328.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 328) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=222474105385 ops=2146652 p=8 *)
Lemma bsim_328_00 : halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_0LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 2146668). vm_cast_no_check (eq_refl (Some true)). Qed.
