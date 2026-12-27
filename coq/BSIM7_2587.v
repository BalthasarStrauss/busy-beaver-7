(* BSIM7_2587.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2587) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1364337964660 ops=27417218 p=12 *)
Lemma bsim_2587_00 : halts (TM_from_str "1RB0LC_1LC0RF_1LA0LD_0RE1LE_1LB---_1RB0RG_1RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27417234). vm_cast_no_check (eq_refl (Some true)). Qed.
