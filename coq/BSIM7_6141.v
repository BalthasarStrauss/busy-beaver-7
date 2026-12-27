(* BSIM7_6141.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6141) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117350788517 ops=27722628 p=12 *)
Lemma bsim_6141_00 : halts (TM_from_str "1RB1RG_0LC1LD_1RE1RD_1LB0LE_1RF1LA_1RD0RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27722644). vm_cast_no_check (eq_refl (Some true)). Qed.
