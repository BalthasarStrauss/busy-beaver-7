(* BSIM7_9262.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9262) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84098568835777 ops=41540824 p=12 *)
Lemma bsim_9262_00 : halts (TM_from_str "1RB1RA_1RC1RG_1RD---_1LE0LE_1RF1LD_1LE1RB_1RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41540840). vm_cast_no_check (eq_refl (Some true)). Qed.
