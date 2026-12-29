(* BSIM7_1304.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1304) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4269041783181268 ops=292260014 p=12 *)
Lemma bsim_1304_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE0LG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 292260030). vm_cast_no_check (eq_refl (Some true)). Qed.
