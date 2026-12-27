(* BSIM7_2652.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2652) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92900023199406 ops=34698094 p=12 *)
Lemma bsim_2652_00 : halts (TM_from_str "1RB0LD_0RC---_1RD0RF_1LE1RG_0LA0LE_0RE1LD_1RF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34698110). vm_cast_no_check (eq_refl (Some true)). Qed.
