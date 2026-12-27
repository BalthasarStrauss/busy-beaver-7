(* BSIM7_2443.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2443) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=189499003766973 ops=33778263 p=8 *)
Lemma bsim_2443_00 : halts (TM_from_str "1RB0RE_1LC0RF_1RD1LC_1LE1RA_0RD0LF_1LE0RG_0LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 33778279). vm_cast_no_check (eq_refl (Some true)). Qed.
