(* BSIM7_17007.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17007) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24281451790419 ops=23481255 p=4 *)
Lemma bsim_17007_00 : halts (TM_from_str "1RB1LD_1RC0LB_1LA1RF_0LF0RE_0RF0LC_1RB1RG_0RE---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 23481271). vm_cast_no_check (eq_refl (Some true)). Qed.
