(* BSIM7_13305.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13305) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34846914295187 ops=21472622 p=8 *)
Lemma bsim_13305_00 : halts (TM_from_str "1RB---_0RC1RG_1RD1LC_1RE1RA_0RF0LE_0LG1RF_1LE1RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21472638). vm_cast_no_check (eq_refl (Some true)). Qed.
