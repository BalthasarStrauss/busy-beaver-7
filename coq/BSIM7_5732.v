(* BSIM7_5732.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5732) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65225479700 ops=21972184 p=12 *)
Lemma bsim_5732_00 : halts (TM_from_str "1RB0RC_1LC1RF_0RA0LD_1LE0RG_1LA0LE_0RA0RD_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21972200). vm_cast_no_check (eq_refl (Some true)). Qed.
