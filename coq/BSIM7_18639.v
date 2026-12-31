(* BSIM7_18639.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18639) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23648583322228 ops=24134337 p=12 *)
Lemma bsim_18639_00 : halts (TM_from_str "1RB---_1RC0RE_1LD0LC_1RB0LC_1RF1LA_1LD1RG_0RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24134353). vm_cast_no_check (eq_refl (Some true)). Qed.
