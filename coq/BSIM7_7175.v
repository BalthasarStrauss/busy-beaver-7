(* BSIM7_7175.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7175) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=249042981621 ops=31392199 p=6 *)
Lemma bsim_7175_00 : halts (TM_from_str "1RB0RE_1LC0RE_1RF0LD_0LE0LB_1RC1RG_1RA0RF_1LC---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 31392215). vm_cast_no_check (eq_refl (Some true)). Qed.
