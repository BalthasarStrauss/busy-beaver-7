(* BSIM7_13039.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13039) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45072490217 ops=31013729 p=12 *)
Lemma bsim_13039_00 : halts (TM_from_str "1RB0LE_1LC1RA_---1LD_1LA1LD_1LF1LA_1RG0RB_0RD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31013745). vm_cast_no_check (eq_refl (Some true)). Qed.
