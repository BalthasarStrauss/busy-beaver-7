(* BSIM7_7608.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7608) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6041933221174009 ops=401478042 p=12 *)
Lemma bsim_7608_00 : halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_0LE0LD_1LF1LD_0RB---_0RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 401478058). vm_cast_no_check (eq_refl (Some true)). Qed.
