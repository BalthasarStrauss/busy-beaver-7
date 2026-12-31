(* BSIM7_16169.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16169) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24278362648248 ops=20635628 p=7 *)
Lemma bsim_16169_00 : halts (TM_from_str "1RB1RD_1RC1LF_1LD1RG_0RE1RA_1LF0RD_0LB0LF_0RD---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20635644). vm_cast_no_check (eq_refl (Some true)). Qed.
