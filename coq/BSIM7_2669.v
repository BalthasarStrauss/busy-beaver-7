(* BSIM7_2669.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2669) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31996731706814 ops=20203503 p=12 *)
Lemma bsim_2669_00 : halts (TM_from_str "1RB0RC_1LC0RA_1RE0LD_0LC1LD_0RF0RG_0LC1RA_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20203519). vm_cast_no_check (eq_refl (Some true)). Qed.
