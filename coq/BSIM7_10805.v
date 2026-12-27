(* BSIM7_10805.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10805) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=136891218327154 ops=45378260 p=12 *)
Lemma bsim_10805_00 : halts (TM_from_str "1RB1LC_1LC1RG_1RE1LD_1RD0LA_---1RF_0RA0RB_1LB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45378276). vm_cast_no_check (eq_refl (Some true)). Qed.
