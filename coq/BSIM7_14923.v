(* BSIM7_14923.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14923) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54162916761 ops=26164525 p=12 *)
Lemma bsim_14923_00 : halts (TM_from_str "1RB0LG_1LB1LC_0LD1RG_1RE0LG_1RF1RD_---1RB_1LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26164541). vm_cast_no_check (eq_refl (Some true)). Qed.
