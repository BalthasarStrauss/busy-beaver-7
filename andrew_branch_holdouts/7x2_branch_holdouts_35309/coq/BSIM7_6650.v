(* BSIM7_6650.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6650) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=778803443187 ops=174766881 p=6 *)
Lemma bsim_6650_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_0LE1LG_1LA0LF_1LE0LC_1LB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 174766897). vm_cast_no_check (eq_refl (Some true)). Qed.
