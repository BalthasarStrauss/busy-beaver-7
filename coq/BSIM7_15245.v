(* BSIM7_15245.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15245) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=70179745019 ops=25645104 p=12 *)
Lemma bsim_15245_00 : ~ halts (TM_from_str "1RB1RA_1LC1RF_1LD0LD_1LE1LB_0RA1RG_1LG0RB_---0LF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 25645120). vm_cast_no_check (eq_refl (Some false)). Qed.
