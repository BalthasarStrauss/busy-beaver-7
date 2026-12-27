(* BSIM7_9963.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9963) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152288015740596 ops=43534305 p=12 *)
Lemma bsim_9963_00 : halts (TM_from_str "1RB1LE_0RC0LF_1RD0RF_0RE0RG_1LA0LE_0LA1LF_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43534321). vm_cast_no_check (eq_refl (Some true)). Qed.
