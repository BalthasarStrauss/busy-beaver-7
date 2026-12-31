(* BSIM7_15654.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15654) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37835098754802 ops=27067478 p=12 *)
Lemma bsim_15654_00 : halts (TM_from_str "1RB0LD_1LC0LE_1RE1LD_1LA0LG_1LB0RF_1RE0RF_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27067494). vm_cast_no_check (eq_refl (Some true)). Qed.
