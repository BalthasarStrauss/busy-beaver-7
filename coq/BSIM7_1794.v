(* BSIM7_1794.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1794) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45795016396 ops=26259534 p=12 *)
Lemma bsim_1794_00 : halts (TM_from_str "1RB0LE_1LC1RA_1RF1LD_1RE1LD_1LF1LA_0LG0RC_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26259550). vm_cast_no_check (eq_refl (Some true)). Qed.
