(* BSIM7_16981.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16981) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32662744990 ops=20908997 p=12 *)
Lemma bsim_16981_00 : halts (TM_from_str "1RB1RD_0RC1LE_1LD1RB_1LA1LD_1RG0LF_1LE1RB_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20909013). vm_cast_no_check (eq_refl (Some true)). Qed.
