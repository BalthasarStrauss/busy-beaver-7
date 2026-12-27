(* BSIM7_2979.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2979) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69211348847 ops=26695312 p=12 *)
Lemma bsim_2979_00 : halts (TM_from_str "1RB1LF_0LC1RA_1LD1LB_0RE1LE_1LG0RA_1RG0RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26695328). vm_cast_no_check (eq_refl (Some true)). Qed.
