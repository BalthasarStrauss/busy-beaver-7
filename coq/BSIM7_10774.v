(* BSIM7_10774.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10774) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10119130287953 ops=45215167 p=6 *)
Lemma bsim_10774_00 : halts (TM_from_str "1RB0LA_1RC1RG_1RD1RG_1LE0RF_0LC1LA_---1RE_1RA0RC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 45215183). vm_cast_no_check (eq_refl (Some true)). Qed.
