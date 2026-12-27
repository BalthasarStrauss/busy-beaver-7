(* BSIM7_8113.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8113) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39860929386225 ops=35832535 p=12 *)
Lemma bsim_8113_00 : halts (TM_from_str "1RB0LG_0RC0RB_0RD1LA_1LD0LE_1LF---_0LG0LF_1LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35832551). vm_cast_no_check (eq_refl (Some true)). Qed.
