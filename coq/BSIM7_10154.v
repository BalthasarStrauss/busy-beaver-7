(* BSIM7_10154.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10154) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8107170824462 ops=33911929 p=8 *)
Lemma bsim_10154_00 : halts (TM_from_str "1RB1LE_1RC0LA_1RD0LF_0LB1RG_---1LF_1LD1LC_0RD0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 33911945). vm_cast_no_check (eq_refl (Some true)). Qed.
