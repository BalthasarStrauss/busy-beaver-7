(* BSIM7_3140.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3140) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=238654441786905 ops=37781382 p=8 *)
Lemma bsim_3140_00 : halts (TM_from_str "1RB1RG_1LC0LD_---0LD_1LE0RD_1LF1LF_1RA1LB_1RE0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 37781398). vm_cast_no_check (eq_refl (Some true)). Qed.
