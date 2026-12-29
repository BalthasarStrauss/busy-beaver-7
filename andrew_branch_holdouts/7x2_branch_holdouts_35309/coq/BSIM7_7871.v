(* BSIM7_7871.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7871) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=385002908326 ops=606131955 p=4 *)
Lemma bsim_7871_00 : halts (TM_from_str "1RB0RA_1LC0RE_1LA1LD_0LB1LG_1LD1RF_0RE0RA_1RF---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 606131971). vm_cast_no_check (eq_refl (Some true)). Qed.
