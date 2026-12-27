(* BSIM7_7857.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7857) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22776985837049 ops=32702537 p=12 *)
Lemma bsim_7857_00 : halts (TM_from_str "1RB1LA_1RC0RG_1LD0RD_1RE0LD_0RF0RA_0LF1LD_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32702553). vm_cast_no_check (eq_refl (Some true)). Qed.
