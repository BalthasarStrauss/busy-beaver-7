(* BSIM7_7396.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7396) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=587891993332704 ops=302971475 p=8 *)
Lemma bsim_7396_00 : halts (TM_from_str "1RB0LE_0RC0RA_0RD1RG_1LE0LF_1LA0LD_1LD1LG_0LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 302971491). vm_cast_no_check (eq_refl (Some true)). Qed.
