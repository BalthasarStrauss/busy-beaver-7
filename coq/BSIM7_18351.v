(* BSIM7_18351.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18351) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13915514885325 ops=21363912 p=12 *)
Lemma bsim_18351_00 : halts (TM_from_str "1RB0LC_0LC0RG_1LF0LD_0RE0LE_1RF---_1LA0LB_0RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21363928). vm_cast_no_check (eq_refl (Some true)). Qed.
