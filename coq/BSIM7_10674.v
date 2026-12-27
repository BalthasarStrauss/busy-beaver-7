(* BSIM7_10674.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10674) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=216882650703212 ops=38896944 p=12 *)
Lemma bsim_10674_00 : halts (TM_from_str "1RB0LD_1RC1LE_1LD0RE_---1LB_1RA1RF_0RG0RB_1RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38896960). vm_cast_no_check (eq_refl (Some true)). Qed.
