(* BSIM7_1012.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1012) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=349465005282 ops=37178803 p=8 *)
Lemma bsim_1012_00 : halts (TM_from_str "1RB1RF_1LC0RD_1RG1LD_1RE1LD_---1RA_1LB0LG_1LD1LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 37178819). vm_cast_no_check (eq_refl (Some true)). Qed.
