(* BSIM7_7399.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7399) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=597283583862925 ops=305969681 p=8 *)
Lemma bsim_7399_00 : halts (TM_from_str "1RB0LE_0RC0RA_0RD1RG_1LE0LF_1LA0LD_1LD1RB_0LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 305969697). vm_cast_no_check (eq_refl (Some true)). Qed.
