(* BSIM7_4198.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4198) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33891245347910 ops=25633738 p=12 *)
Lemma bsim_4198_00 : halts (TM_from_str "1RB0LE_1RC---_1LC0RD_0RG1RE_1LF1LG_1LD1LD_0LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633754). vm_cast_no_check (eq_refl (Some true)). Qed.
