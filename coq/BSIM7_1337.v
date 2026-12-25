(* BSIM7_1337.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1337) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46651768817771 ops=21521983 p=12 *)
Lemma bsim_1337_00 : halts (TM_from_str "1RB0RE_0RC0RG_1LD0RB_0LE0LC_1RF0LC_0RA1LC_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21521999). vm_cast_no_check (eq_refl (Some true)). Qed.
