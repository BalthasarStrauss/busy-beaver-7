(* BSIM7_1534.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1534) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=508888252265 ops=2814604 p=12 *)
Lemma bsim_1534_00 : halts (TM_from_str "1RB0LA_0LC0RC_1RD1LA_1LA0RE_1LA0RF_1RG---_0RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2814620). vm_cast_no_check (eq_refl (Some true)). Qed.
