(* BSIM7_2738.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2738) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38457793667 ops=21809218 p=6 *)
Lemma bsim_2738_00 : halts (TM_from_str "1RB1RG_1RC0RD_1RD1RA_0LE0LD_1RF1LD_0RA1LE_0RF---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 21809234). vm_cast_no_check (eq_refl (Some true)). Qed.
