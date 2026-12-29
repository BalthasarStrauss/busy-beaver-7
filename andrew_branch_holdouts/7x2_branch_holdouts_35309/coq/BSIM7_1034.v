(* BSIM7_1034.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1034) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=655913692 ops=2129942 p=8 *)
Lemma bsim_1034_00 : ~ halts (TM_from_str "1RB0LD_1RC0RF_1LD0RD_0RE0LA_0LF1RG_1RA1RE_1RD---") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 2129958). vm_cast_no_check (eq_refl (Some false)). Qed.
