(* BSIM7_8236.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8236) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86944027020760 ops=38534125 p=7 *)
Lemma bsim_8236_00 : halts (TM_from_str "1RB1LC_0LC0RD_1LA1LB_0LD1LE_1RF1LG_1LC0RF_---0LA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 38534141). vm_cast_no_check (eq_refl (Some true)). Qed.
