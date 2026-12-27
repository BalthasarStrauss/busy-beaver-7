(* BSIM7_9707.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9707) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=422212465069485 ops=37815298 p=12 *)
Lemma bsim_9707_00 : halts (TM_from_str "1RB1RG_0LC---_0LE1LD_0LC1LC_1RF1LE_0RG0RC_1RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37815314). vm_cast_no_check (eq_refl (Some true)). Qed.
