(* BSIM7_16725.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16725) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42617059245 ops=20964823 p=12 *)
Lemma bsim_16725_00 : halts (TM_from_str "1RB1LA_0RC1RD_1LD0LA_1LC0LE_---0RF_1LG1RG_1RE0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20964839). vm_cast_no_check (eq_refl (Some true)). Qed.
