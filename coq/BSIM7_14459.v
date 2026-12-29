(* BSIM7_14459.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14459) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67059038902 ops=24085188 p=12 *)
Lemma bsim_14459_00 : halts (TM_from_str "1RB0RC_1LC0LA_1RG0LD_1LE1RB_1RF1LA_1RA1RE_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24085204). vm_cast_no_check (eq_refl (Some true)). Qed.
