(* BSIM7_7918.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7918) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18048584044852899 ops=953207778 p=6 *)
Lemma bsim_7918_00 : halts (TM_from_str "1RB0LG_1LC1RE_1LD0LB_1LA1LB_1LE0RF_0RD1RB_0RE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 953207794). vm_cast_no_check (eq_refl (Some true)). Qed.
