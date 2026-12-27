(* BSIM7_2469.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2469) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79672581548291 ops=34103007 p=7 *)
Lemma bsim_2469_00 : halts (TM_from_str "1RB0LC_0RC1RD_0LD1LF_0RE1LG_1LD0LF_1LA---_1LA0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34103023). vm_cast_no_check (eq_refl (Some true)). Qed.
