(* BSIM7_4136.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4136) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=187968831725144 ops=35383065 p=12 *)
Lemma bsim_4136_00 : halts (TM_from_str "1RB0LA_0RC0RD_1LD0RE_0LE---_1RG1LF_0LA1RA_0RA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35383081). vm_cast_no_check (eq_refl (Some true)). Qed.
