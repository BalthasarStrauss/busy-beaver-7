(* BSIM7_10771.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10771) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=124057642488538 ops=45212096 p=8 *)
Lemma bsim_10771_00 : halts (TM_from_str "1RB1LF_1RC0LD_0RD0LE_1LE0LA_1LB0RB_0RE0LG_---0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 45212112). vm_cast_no_check (eq_refl (Some true)). Qed.
