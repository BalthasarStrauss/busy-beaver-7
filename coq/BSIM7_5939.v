(* BSIM7_5939.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5939) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26388380741862 ops=23915092 p=12 *)
Lemma bsim_5939_00 : halts (TM_from_str "1RB1LG_1RC0RB_1LD0LF_1RD0LE_---1LF_0LA0RA_1LF1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23915108). vm_cast_no_check (eq_refl (Some true)). Qed.
