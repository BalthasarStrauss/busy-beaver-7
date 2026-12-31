(* BSIM7_17073.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17073) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33913867286091 ops=22307804 p=12 *)
Lemma bsim_17073_00 : halts (TM_from_str "1RB1LE_1RC0LG_1LD0RF_0LB0LA_0LA1RD_0RE1RF_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22307820). vm_cast_no_check (eq_refl (Some true)). Qed.
