(* BSIM7_4374.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4374) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24362927706991 ops=34871149 p=10 *)
Lemma bsim_4374_00 : halts (TM_from_str "1RB1RF_1LC0RC_1RD0LC_0RB0RE_1RA1LB_---1RG_1RE1RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34871165). vm_cast_no_check (eq_refl (Some true)). Qed.
