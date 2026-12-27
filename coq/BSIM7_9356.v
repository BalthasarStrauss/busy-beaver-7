(* BSIM7_9356.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9356) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100918225150835 ops=42015241 p=12 *)
Lemma bsim_9356_00 : halts (TM_from_str "1RB---_1LC1LB_0LA1LD_1LE0LG_1RF0RF_0RC1RE_0LA1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42015257). vm_cast_no_check (eq_refl (Some true)). Qed.
