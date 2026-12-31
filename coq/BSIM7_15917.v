(* BSIM7_15917.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15917) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=125331982893520 ops=27704591 p=10 *)
Lemma bsim_15917_00 : halts (TM_from_str "1RB0RC_1LC---_1LC1RD_1RG1LE_1RF0LE_0RC1RD_1RF0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27704607). vm_cast_no_check (eq_refl (Some true)). Qed.
