(* BSIM7_18074.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18074) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40225969385221 ops=20733450 p=12 *)
Lemma bsim_18074_00 : halts (TM_from_str "1RB0RC_0LC0RF_0RE1LD_1LE---_1LA0LE_0RG0LD_1LG1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20733466). vm_cast_no_check (eq_refl (Some true)). Qed.
