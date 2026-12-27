(* BSIM7_9818.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9818) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=223272476946554 ops=43048512 p=12 *)
Lemma bsim_9818_00 : halts (TM_from_str "1RB1LA_1RC0RE_1LD0LC_0RB0LD_1LF1RF_1RG---_0RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43048528). vm_cast_no_check (eq_refl (Some true)). Qed.
