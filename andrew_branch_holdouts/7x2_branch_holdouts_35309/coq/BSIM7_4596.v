(* BSIM7_4596.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4596) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59813046254 ops=54157991 p=12 *)
Lemma bsim_4596_00 : halts (TM_from_str "1RB0RD_1LC---_1LA0LD_1LE1RD_1LF0LG_1RA1LC_0RE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54158007). vm_cast_no_check (eq_refl (Some true)). Qed.
