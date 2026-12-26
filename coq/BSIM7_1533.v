(* BSIM7_1533.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1533) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17471527315393 ops=20767184 p=12 *)
Lemma bsim_1533_00 : halts (TM_from_str "1RB0LD_1RC0RG_1LA1RD_0LE0LB_1RA0LF_0RB1RF_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20767200). vm_cast_no_check (eq_refl (Some true)). Qed.
