(* BSIM7_1081.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1081) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176980592 ops=21075857 p=12 *)
Lemma bsim_1081_00 : halts (TM_from_str "1RB0RD_1RC---_1LA0LG_1LE1RD_0LG1LF_0LD0LC_1RG0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21075873). vm_cast_no_check (eq_refl (Some true)). Qed.
