(* BSIM7_17211.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17211) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25020094865080 ops=24108910 p=12 *)
Lemma bsim_17211_00 : halts (TM_from_str "1RB1RD_1LC1RA_0LE0RA_1RC1RE_1RG1LF_1LE0LF_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24108926). vm_cast_no_check (eq_refl (Some true)). Qed.
