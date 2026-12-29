(* BSIM7_15213.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15213) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15321228762966 ops=22022121 p=12 *)
Lemma bsim_15213_00 : halts (TM_from_str "1RB0RE_0RC0LE_1RD1RF_1RE---_1LB1LE_0RG0RA_1RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22022137). vm_cast_no_check (eq_refl (Some true)). Qed.
