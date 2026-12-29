(* BSIM7_15137.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15137) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8936919075984 ops=23570730 p=12 *)
Lemma bsim_15137_00 : halts (TM_from_str "1RB1LD_1LC0RC_1LA1RD_0LD1RE_0RB1LF_---1RG_1LE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23570746). vm_cast_no_check (eq_refl (Some true)). Qed.
