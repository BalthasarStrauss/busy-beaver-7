(* BSIM7_7841.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7841) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=208864222554250 ops=32284141 p=12 *)
Lemma bsim_7841_00 : halts (TM_from_str "1RB0LA_1LB0RC_1RE0LD_1LA1RF_1RD0RE_0RB0RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32284157). vm_cast_no_check (eq_refl (Some true)). Qed.
