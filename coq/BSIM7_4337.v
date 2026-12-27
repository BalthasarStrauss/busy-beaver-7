(* BSIM7_4337.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4337) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3161893986302 ops=29700425 p=8 *)
Lemma bsim_4337_00 : halts (TM_from_str "1RB0LC_0RC0RA_1LD0RE_1LA0LD_1RG1RF_0LA---_0RA1LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29700441). vm_cast_no_check (eq_refl (Some true)). Qed.
