(* BSIM7_10845.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10845) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39784475847 ops=45583336 p=4 *)
Lemma bsim_10845_00 : halts (TM_from_str "1RB0RD_1RC---_0LD0RG_1LF0RE_1LC1LF_1RC0LF_1RA0RC") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 45583352). vm_cast_no_check (eq_refl (Some true)). Qed.
