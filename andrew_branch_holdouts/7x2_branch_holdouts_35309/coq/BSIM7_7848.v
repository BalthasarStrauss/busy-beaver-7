(* BSIM7_7848.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7848) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19615649290902363 ops=497598575 p=12 *)
Lemma bsim_7848_00 : halts (TM_from_str "1RB0LD_1RC0RB_1LA1LF_0LG1LE_1LC---_1LD1LA_0RE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 497598591). vm_cast_no_check (eq_refl (Some true)). Qed.
