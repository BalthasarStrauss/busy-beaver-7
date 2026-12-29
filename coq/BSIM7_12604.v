(* BSIM7_12604.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12604) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=276307882303 ops=41150130 p=12 *)
Lemma bsim_12604_00 : halts (TM_from_str "1RB0RD_1LC0RF_1RG0LD_1LE0RC_0LF0LE_0RA0LA_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41150146). vm_cast_no_check (eq_refl (Some true)). Qed.
