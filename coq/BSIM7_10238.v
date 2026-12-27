(* BSIM7_10238.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10238) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78181485981841 ops=43882425 p=12 *)
Lemma bsim_10238_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0RB_0LG1LE_1LF---_1LD1LG_1LA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43882441). vm_cast_no_check (eq_refl (Some true)). Qed.
