(* BSIM7_3471.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3471) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82405733051996 ops=20903212 p=12 *)
Lemma bsim_3471_00 : halts (TM_from_str "1RB0RE_1RC1RF_1RD1LA_1LC1RC_---0RC_0LG0RA_0LB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20903228). vm_cast_no_check (eq_refl (Some true)). Qed.
