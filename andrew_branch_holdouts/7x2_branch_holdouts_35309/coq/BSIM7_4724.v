(* BSIM7_4724.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4724) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95893062741 ops=55979775 p=12 *)
Lemma bsim_4724_00 : halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RF1LE_---0LD_1RG0RC_1LB1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 55979791). vm_cast_no_check (eq_refl (Some true)). Qed.
