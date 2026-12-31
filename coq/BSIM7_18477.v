(* BSIM7_18477.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18477) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17386410155114 ops=20050894 p=12 *)
Lemma bsim_18477_00 : halts (TM_from_str "1RB0RF_0RC1RG_1LD1RE_0RE1RD_1RA1LF_0LE0LF_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20050910). vm_cast_no_check (eq_refl (Some true)). Qed.
