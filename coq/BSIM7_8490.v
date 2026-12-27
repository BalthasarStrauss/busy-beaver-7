(* BSIM7_8490.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8490) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=203394344382040 ops=40123019 p=12 *)
Lemma bsim_8490_00 : halts (TM_from_str "1RB0RE_1LC1RD_1LA0LC_0LA0RF_0RB0LF_1RB1RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40123035). vm_cast_no_check (eq_refl (Some true)). Qed.
