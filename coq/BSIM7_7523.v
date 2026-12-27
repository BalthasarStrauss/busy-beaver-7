(* BSIM7_7523.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7523) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4468525709357 ops=23570710 p=12 *)
Lemma bsim_7523_00 : halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_1LD1RE_1LC0LF_---0LG_1LE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23570726). vm_cast_no_check (eq_refl (Some true)). Qed.
