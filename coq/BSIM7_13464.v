(* BSIM7_13464.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13464) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=351843897051193 ops=42076156 p=12 *)
Lemma bsim_13464_00 : halts (TM_from_str "1RB1LC_1LC1RF_1RD0RA_1LE1RC_---0LF_1LG0LE_1RB0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42076172). vm_cast_no_check (eq_refl (Some true)). Qed.
