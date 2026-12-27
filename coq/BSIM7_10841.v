(* BSIM7_10841.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10841) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=230988564489707 ops=45557649 p=12 *)
Lemma bsim_10841_00 : halts (TM_from_str "1RB0RA_0LC1LE_1LA1LD_0LB0RG_---1LF_1RG0LG_1LD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45557665). vm_cast_no_check (eq_refl (Some true)). Qed.
