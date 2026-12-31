(* BSIM7_16109.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16109) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50853348597186 ops=20265137 p=12 *)
Lemma bsim_16109_00 : halts (TM_from_str "1RB0LD_0RC---_0RD1RG_1LD1RE_1LE1LF_1LB0LG_0LA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20265153). vm_cast_no_check (eq_refl (Some true)). Qed.
