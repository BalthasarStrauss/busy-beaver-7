(* BSIM7_5341.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5341) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51307731094352 ops=20278672 p=12 *)
Lemma bsim_5341_00 : halts (TM_from_str "1RB1LE_1LC1RF_0RD0LC_1LB0RA_1RD0RG_1RE0LD_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20278688). vm_cast_no_check (eq_refl (Some true)). Qed.
