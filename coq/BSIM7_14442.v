(* BSIM7_14442.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14442) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33264282235534 ops=22983870 p=10 *)
Lemma bsim_14442_00 : halts (TM_from_str "1RB1LC_1RC0RF_1RD0LC_1LE0RA_---1LC_0RG1RG_0RB0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22983886). vm_cast_no_check (eq_refl (Some true)). Qed.
