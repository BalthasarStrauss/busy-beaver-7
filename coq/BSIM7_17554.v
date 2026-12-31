(* BSIM7_17554.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17554) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1297860386386 ops=22832017 p=12 *)
Lemma bsim_17554_00 : halts (TM_from_str "1RB0LE_0RC0RC_1LD0RF_0LA1LG_1LC1LF_0RD0RA_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22832033). vm_cast_no_check (eq_refl (Some true)). Qed.
