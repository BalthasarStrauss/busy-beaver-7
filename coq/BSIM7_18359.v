(* BSIM7_18359.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18359) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11110292972759 ops=22862069 p=8 *)
Lemma bsim_18359_00 : halts (TM_from_str "1RB0LA_0RC0RD_1LA1RG_1LC0RE_1RA1LF_1RE1RB_---1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22862085). vm_cast_no_check (eq_refl (Some true)). Qed.
