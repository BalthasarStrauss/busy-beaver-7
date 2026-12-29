(* BSIM7_1105.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1105) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=1814183012 ops=2224256 p=8 *)
Lemma bsim_1105_00 : ~ halts (TM_from_str "1RB1RG_0RC0RE_1LD1LB_1LE1LC_0RG0RF_---0LC_0RD0RA") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 2224272). vm_cast_no_check (eq_refl (Some false)). Qed.
