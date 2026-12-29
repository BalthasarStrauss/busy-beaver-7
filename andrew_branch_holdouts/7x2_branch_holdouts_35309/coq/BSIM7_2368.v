(* BSIM7_2368.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2368) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44074611681 ops=14548014 p=10 *)
Lemma bsim_2368_00 : halts (TM_from_str "1RB0RF_1RC0RA_1LD0RE_0RB0LE_0LF0LC_0RG0LD_1RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 14548030). vm_cast_no_check (eq_refl (Some true)). Qed.
