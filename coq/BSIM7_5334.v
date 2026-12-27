(* BSIM7_5334.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5334) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48765176286303 ops=34415995 p=10 *)
Lemma bsim_5334_00 : halts (TM_from_str "1RB1RE_0LC---_1LD1LC_0RA0LC_1RF0RE_0RG1RD_1RC1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34416011). vm_cast_no_check (eq_refl (Some true)). Qed.
