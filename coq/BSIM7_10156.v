(* BSIM7_10156.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10156) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79672572600103 ops=34103007 p=7 *)
Lemma bsim_10156_00 : halts (TM_from_str "1RB0LC_1LA1RD_0LD1LF_0RE1LG_0LF0LG_1LA---_1LA0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34103023). vm_cast_no_check (eq_refl (Some true)). Qed.
