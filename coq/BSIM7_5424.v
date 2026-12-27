(* BSIM7_5424.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5424) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135009117036 ops=29850219 p=12 *)
Lemma bsim_5424_00 : halts (TM_from_str "1RB1LE_0RC1RB_0LD1RF_1LA0LG_1LD0LB_---1RE_1LA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29850235). vm_cast_no_check (eq_refl (Some true)). Qed.
