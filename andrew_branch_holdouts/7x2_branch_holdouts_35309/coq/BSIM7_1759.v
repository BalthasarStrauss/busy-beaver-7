(* BSIM7_1759.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1759) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74309077864 ops=4747937 p=12 *)
Lemma bsim_1759_00 : halts (TM_from_str "1RB0RA_1LC0RD_0LD0LB_1RA0LE_0LF---_0LA1LG_1RB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 4747953). vm_cast_no_check (eq_refl (Some true)). Qed.
