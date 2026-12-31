(* BSIM7_18451.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18451) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103531156758 ops=23301369 p=12 *)
Lemma bsim_18451_00 : halts (TM_from_str "1RB0LE_1LC1LB_1RE1LD_1RA0LC_1RG1RF_1RA0RE_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23301385). vm_cast_no_check (eq_refl (Some true)). Qed.
