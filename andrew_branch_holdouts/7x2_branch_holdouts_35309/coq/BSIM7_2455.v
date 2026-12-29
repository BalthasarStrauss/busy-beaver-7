(* BSIM7_2455.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2455) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21895237456 ops=16331121 p=6 *)
Lemma bsim_2455_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_0LE1LF_1LA0LF_1LE0RG_0LB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 16331137). vm_cast_no_check (eq_refl (Some true)). Qed.
