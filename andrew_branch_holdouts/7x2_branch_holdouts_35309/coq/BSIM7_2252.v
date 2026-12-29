(* BSIM7_2252.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2252) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13501183693 ops=11998673 p=12 *)
Lemma bsim_2252_00 : halts (TM_from_str "1RB---_1LC1RE_1LD0LB_1RB1LF_0RB0RC_1LG1LE_1RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 11998689). vm_cast_no_check (eq_refl (Some true)). Qed.
