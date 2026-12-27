(* BSIM7_6037.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6037) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93423117498324 ops=37182429 p=12 *)
Lemma bsim_6037_00 : halts (TM_from_str "1RB1RC_1LC1LF_0RA1RD_1RE1LE_---0LF_1LB1RG_1RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37182445). vm_cast_no_check (eq_refl (Some true)). Qed.
