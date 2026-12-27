(* BSIM7_3046.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3046) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24362942773021 ops=34871149 p=10 *)
Lemma bsim_3046_00 : halts (TM_from_str "1RB1RF_1LC0RC_1RD0LC_0RB0RE_1RA1LB_---1RG_1RE1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34871165). vm_cast_no_check (eq_refl (Some true)). Qed.
