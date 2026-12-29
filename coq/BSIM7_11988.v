(* BSIM7_11988.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11988) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41915012827461 ops=26645160 p=12 *)
Lemma bsim_11988_00 : halts (TM_from_str "1RB1LD_1LC0RE_1LA0RD_0LG1LC_0RB0LF_1RE---_0LE1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26645176). vm_cast_no_check (eq_refl (Some true)). Qed.
