(* BSIM7_13679.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13679) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57127209633883 ops=20761076 p=10 *)
Lemma bsim_13679_00 : halts (TM_from_str "1RB0RG_1LC0RA_0LF0LD_1RD0LE_1LB1RA_1LA---_0LF0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20761092). vm_cast_no_check (eq_refl (Some true)). Qed.
