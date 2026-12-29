(* BSIM7_13643.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13643) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42597536889 ops=20964823 p=12 *)
Lemma bsim_13643_00 : halts (TM_from_str "1RB1LA_0RC1RD_1LD0LA_1LC0RE_1LF1RF_1RG0RC_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20964839). vm_cast_no_check (eq_refl (Some true)). Qed.
