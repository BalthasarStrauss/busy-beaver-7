(* BSIM7_7781.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7781) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=150707578872 ops=30373953 p=12 *)
Lemma bsim_7781_00 : halts (TM_from_str "1RB1LE_1RC0RC_1LD1RD_1RF0LE_1LA0LB_---0RG_1RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30373969). vm_cast_no_check (eq_refl (Some true)). Qed.
