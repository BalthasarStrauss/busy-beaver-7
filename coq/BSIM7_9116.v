(* BSIM7_9116.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9116) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=170597212891 ops=26670168 p=8 *)
Lemma bsim_9116_00 : halts (TM_from_str "1RB1RE_0LC0RF_1RC0RD_0LE0RA_1LB0RG_1RD1LD_1LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26670184). vm_cast_no_check (eq_refl (Some true)). Qed.
