(* BSIM7_2993.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2993) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36143039874 ops=26166416 p=12 *)
Lemma bsim_2993_00 : halts (TM_from_str "1RB0LE_0RC1RA_1LC1RD_0RE1LD_0RF1LA_1RG---_1LF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.
