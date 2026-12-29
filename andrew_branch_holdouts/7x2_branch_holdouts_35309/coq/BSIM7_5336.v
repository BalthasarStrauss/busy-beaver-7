(* BSIM7_5336.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5336) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148180944542 ops=87855103 p=10 *)
Lemma bsim_5336_00 : halts (TM_from_str "1RB0RD_1LC1RB_0LG1LA_1RE0LD_1RF1LE_0LF0RB_---0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 87855119). vm_cast_no_check (eq_refl (Some true)). Qed.
