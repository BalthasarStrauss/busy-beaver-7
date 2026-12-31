(* BSIM7_18551.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18551) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24281451790419 ops=23481255 p=4 *)
Lemma bsim_18551_00 : halts (TM_from_str "1RB1RG_1RC0LB_1LD1RA_1RB1LE_0LA0RF_0RA0LC_0RF---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 23481271). vm_cast_no_check (eq_refl (Some true)). Qed.
