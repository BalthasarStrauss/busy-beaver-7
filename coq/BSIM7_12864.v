(* BSIM7_12864.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12864) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88262990442525 ops=31659152 p=12 *)
Lemma bsim_12864_00 : halts (TM_from_str "1RB0RD_1LC0RG_1LD0LC_1RE0RF_0RA1RE_1RD0LA_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31659168). vm_cast_no_check (eq_refl (Some true)). Qed.
