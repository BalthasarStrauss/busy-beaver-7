(* BSIM7_5305.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5305) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=183336323667293 ops=33814785 p=7 *)
Lemma bsim_5305_00 : halts (TM_from_str "1RB0LA_0RC1RD_0LD0RA_1LE0RF_1RA0LE_1RA1RG_0LD---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 33814801). vm_cast_no_check (eq_refl (Some true)). Qed.
