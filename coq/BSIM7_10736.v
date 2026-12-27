(* BSIM7_10736.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10736) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=292898628774949 ops=45022168 p=12 *)
Lemma bsim_10736_00 : halts (TM_from_str "1RB1RG_0RC0RF_0RD1RF_1LE1RA_0LA0LE_0LA0LD_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45022184). vm_cast_no_check (eq_refl (Some true)). Qed.
