(* BSIM7_2134.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2134) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22254934835 ops=8902981 p=4 *)
Lemma bsim_2134_00 : halts (TM_from_str "1RB0LC_1LA0RE_0RD0LA_1RE---_1RG1RF_0RB0RC_1RA0RA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 8902997). vm_cast_no_check (eq_refl (Some true)). Qed.
