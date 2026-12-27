(* BSIM7_3605.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3605) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4122202840324 ops=39406106 p=12 *)
Lemma bsim_3605_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LC1LE_0RA1RB_1RG0RF_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39406122). vm_cast_no_check (eq_refl (Some true)). Qed.
