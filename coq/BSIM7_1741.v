(* BSIM7_1741.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1741) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38876919091080 ops=25713050 p=12 *)
Lemma bsim_1741_00 : halts (TM_from_str "1RB0RA_1LC1RG_1RE0LD_1LC1RE_0LC0RF_1RA1LF_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25713066). vm_cast_no_check (eq_refl (Some true)). Qed.
