(* BSIM7_2225.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2225) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26597448950 ops=11432039 p=12 *)
Lemma bsim_2225_00 : halts (TM_from_str "1RB---_1RC0LD_1LD0RA_1RF0LE_1LB1LC_0RG0RE_1RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 11432055). vm_cast_no_check (eq_refl (Some true)). Qed.
