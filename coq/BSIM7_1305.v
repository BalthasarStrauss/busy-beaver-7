(* BSIM7_1305.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1305) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31760812262 ops=21777820 p=6 *)
Lemma bsim_1305_00 : halts (TM_from_str "1RB---_0LC0RB_0RE0LD_1LC0RF_1RB1RF_1LD1LG_0LF1LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 21777836). vm_cast_no_check (eq_refl (Some true)). Qed.
