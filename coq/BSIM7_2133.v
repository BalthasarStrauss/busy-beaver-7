(* BSIM7_2133.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2133) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58773890379719 ops=30254019 p=12 *)
Lemma bsim_2133_00 : halts (TM_from_str "1RB0LF_1LC0RF_0LE0LD_1LC0LD_0RA0RG_0LF1RG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30254035). vm_cast_no_check (eq_refl (Some true)). Qed.
