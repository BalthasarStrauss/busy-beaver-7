(* BSIM7_16204.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16204) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26521189814 ops=20854864 p=8 *)
Lemma bsim_16204_00 : halts (TM_from_str "1RB1RE_1RC0LF_0LD0RG_1RA1LD_1RF0LE_0RD0LD_0RC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20854880). vm_cast_no_check (eq_refl (Some true)). Qed.
