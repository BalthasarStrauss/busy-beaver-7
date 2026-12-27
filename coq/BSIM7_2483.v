(* BSIM7_2483.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2483) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34436454281 ops=34245506 p=12 *)
Lemma bsim_2483_00 : halts (TM_from_str "1RB0RB_1LC0RG_0RF1LD_0LE1LC_1RF0LD_0LG1RE_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34245522). vm_cast_no_check (eq_refl (Some true)). Qed.
