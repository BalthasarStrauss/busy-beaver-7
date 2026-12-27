(* BSIM7_2371.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2371) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58194689011893 ops=32925703 p=12 *)
Lemma bsim_2371_00 : halts (TM_from_str "1RB0LB_1LC0RE_0LC0LD_1LA0LF_1RA0RG_0RB0LE_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32925719). vm_cast_no_check (eq_refl (Some true)). Qed.
