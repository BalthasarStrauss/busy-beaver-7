(* BSIM7_3125.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3125) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38274180002449 ops=37596648 p=9 *)
Lemma bsim_3125_00 : halts (TM_from_str "1RB1RG_1RC0RE_1LD0LC_0RE0LC_1RF1LE_0RA1RD_0RE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 37596664). vm_cast_no_check (eq_refl (Some true)). Qed.
