(* BSIM7_3573.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3573) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62152687781030 ops=31111480 p=12 *)
Lemma bsim_3573_00 : halts (TM_from_str "1RB0RC_1LA0LD_0RF1RD_1LE1RA_0LC0LE_1LA1RG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31111496). vm_cast_no_check (eq_refl (Some true)). Qed.
