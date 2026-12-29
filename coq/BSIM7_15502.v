(* BSIM7_15502.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15502) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81744450156447 ops=26594642 p=12 *)
Lemma bsim_15502_00 : halts (TM_from_str "1RB1LF_0LC0RF_1RD1LD_0LE0LC_1LA1RE_1RG1LC_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26594658). vm_cast_no_check (eq_refl (Some true)). Qed.
