(* BSIM7_14488.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14488) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65529671049 ops=25206292 p=10 *)
Lemma bsim_14488_00 : halts (TM_from_str "1RB1LA_1LA1LC_1RD1LD_1RE0LF_1RF0RC_1RG0LA_1RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25206308). vm_cast_no_check (eq_refl (Some true)). Qed.
