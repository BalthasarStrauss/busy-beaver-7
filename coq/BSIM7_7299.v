(* BSIM7_7299.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7299) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=122444121015 ops=31373278 p=8 *)
Lemma bsim_7299_00 : halts (TM_from_str "1RB0LE_0RC1RG_0LD---_1LA1LD_0LF1LG_1LC0RD_1LA0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31373294). vm_cast_no_check (eq_refl (Some true)). Qed.
