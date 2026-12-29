(* BSIM7_3819.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3819) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37414564550 ops=32458042 p=12 *)
Lemma bsim_3819_00 : halts (TM_from_str "1RB---_1LC1RB_0LB0LD_1RE1LD_1LB1RF_1RG0RB_0LA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32458058). vm_cast_no_check (eq_refl (Some true)). Qed.
