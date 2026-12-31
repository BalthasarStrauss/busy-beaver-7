(* BSIM7_17118.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17118) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35191253369538 ops=23750971 p=12 *)
Lemma bsim_17118_00 : halts (TM_from_str "1RB1RF_0RC0RG_1RD0RC_1LE1RA_1RF0LE_0LF0LD_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23750987). vm_cast_no_check (eq_refl (Some true)). Qed.
