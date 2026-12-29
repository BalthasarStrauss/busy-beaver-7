(* BSIM7_7629.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7629) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8055913201107736 ops=436983028 p=12 *)
Lemma bsim_7629_00 : halts (TM_from_str "1RB---_0LC1RG_1LF1RD_0RE0RA_1RC0LG_0RB0LF_1RD0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 436983044). vm_cast_no_check (eq_refl (Some true)). Qed.
