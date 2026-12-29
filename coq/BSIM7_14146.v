(* BSIM7_14146.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14146) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18802734005538 ops=21870248 p=10 *)
Lemma bsim_14146_00 : halts (TM_from_str "1RB1RE_1LC1LB_1RD0LB_---0LE_0RA1RF_1RE1RG_1RD0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21870264). vm_cast_no_check (eq_refl (Some true)). Qed.
