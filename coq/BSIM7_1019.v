(* BSIM7_1019.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1019) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3340602136957 ops=37909314 p=8 *)
Lemma bsim_1019_00 : halts (TM_from_str "1RB0LC_1LC0RE_0LE1RD_---1LE_0RF0LB_1RG0LF_0RA1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 37909330). vm_cast_no_check (eq_refl (Some true)). Qed.
