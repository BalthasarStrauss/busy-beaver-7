(* BSIM7_15940.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15940) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40124042829532 ops=27786313 p=12 *)
Lemma bsim_15940_00 : halts (TM_from_str "1RB1LG_1RC1LB_1LD0RE_0RB0RC_1LF0LD_1LA1LE_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27786329). vm_cast_no_check (eq_refl (Some true)). Qed.
