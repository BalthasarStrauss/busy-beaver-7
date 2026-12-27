(* BSIM7_10346.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10346) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=159348909389462 ops=44076710 p=12 *)
Lemma bsim_10346_00 : halts (TM_from_str "1RB1LC_0LA0RD_1LA0LE_0RB1RD_0RE1LF_0LD1LG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44076726). vm_cast_no_check (eq_refl (Some true)). Qed.
