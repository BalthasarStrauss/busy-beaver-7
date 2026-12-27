(* BSIM7_7837.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7837) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39811306574930 ops=32172693 p=8 *)
Lemma bsim_7837_00 : halts (TM_from_str "1RB0RA_0LC0RE_1LF1LD_1LA---_0RG1LC_1LE0LC_1RA0LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 32172709). vm_cast_no_check (eq_refl (Some true)). Qed.
