(* BSIM7_15775.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15775) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44864779252894 ops=21695161 p=12 *)
Lemma bsim_15775_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_0LE1LE_0RF0LA_1LA0LG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21695177). vm_cast_no_check (eq_refl (Some true)). Qed.
