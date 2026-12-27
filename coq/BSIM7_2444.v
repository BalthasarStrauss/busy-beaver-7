(* BSIM7_2444.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2444) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46326334088 ops=33803112 p=5 *)
Lemma bsim_2444_00 : halts (TM_from_str "1RB1RG_1RC0RE_1LD1RA_0LF0LC_0RB0RD_0LA0LF_0RB---") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 33803128). vm_cast_no_check (eq_refl (Some true)). Qed.
