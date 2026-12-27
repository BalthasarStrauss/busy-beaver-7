(* BSIM7_6352.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6352) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=239995895214150 ops=35383065 p=12 *)
Lemma bsim_6352_00 : halts (TM_from_str "1RB0LA_0RC0RD_1LD0RE_0LE---_1RG1LF_0LA1RF_0RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35383081). vm_cast_no_check (eq_refl (Some true)). Qed.
