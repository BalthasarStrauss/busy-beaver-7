(* BSIM7_9387.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9387) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=216167949402167 ops=42176320 p=12 *)
Lemma bsim_9387_00 : halts (TM_from_str "1RB1RF_0RC0LA_0LD0RA_1LE1RA_1RC0LE_1RD1RG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42176336). vm_cast_no_check (eq_refl (Some true)). Qed.
