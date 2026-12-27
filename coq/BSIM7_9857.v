(* BSIM7_9857.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9857) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4103254846501 ops=43153243 p=6 *)
Lemma bsim_9857_00 : halts (TM_from_str "1RB---_1RC1RB_1LD0RB_1LA0LE_1LF0LF_1LG1LE_1LC1LG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 43153259). vm_cast_no_check (eq_refl (Some true)). Qed.
