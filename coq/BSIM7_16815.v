(* BSIM7_16815.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16815) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127245986991399 ops=23042101 p=12 *)
Lemma bsim_16815_00 : halts (TM_from_str "1RB---_0LB1LC_1LD1LC_0LE1LF_0RF1LE_1RG0LA_1LA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23042117). vm_cast_no_check (eq_refl (Some true)). Qed.
