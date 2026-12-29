(* BSIM7_3957.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3957) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84051033294197 ops=36179588 p=12 *)
Lemma bsim_3957_00 : halts (TM_from_str "1RB0RC_1LA0LD_1RF1RD_1LE1RA_0LC0LE_0LD0RG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36179604). vm_cast_no_check (eq_refl (Some true)). Qed.
