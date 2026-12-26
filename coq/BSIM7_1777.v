(* BSIM7_1777.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1777) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72143838686 ops=26143214 p=12 *)
Lemma bsim_1777_00 : halts (TM_from_str "1RB0RC_1LC1RA_1LA0LD_1LE1LD_0RF1LA_---1RG_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26143230). vm_cast_no_check (eq_refl (Some true)). Qed.
