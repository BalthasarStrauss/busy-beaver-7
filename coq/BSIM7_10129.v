(* BSIM7_10129.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10129) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=163855658384 ops=30784709 p=12 *)
Lemma bsim_10129_00 : halts (TM_from_str "1RB0LC_1LA1RG_0RC0LD_1RE0RD_0LF1RF_---1LB_0RD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30784725). vm_cast_no_check (eq_refl (Some true)). Qed.
