(* BSIM7_4251.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4251) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=205423331676177 ops=32882759 p=12 *)
Lemma bsim_4251_00 : halts (TM_from_str "1RB0RC_0LC---_0RG1RD_1LE0RD_1LF0LE_1LC0LA_1LD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32882775). vm_cast_no_check (eq_refl (Some true)). Qed.
