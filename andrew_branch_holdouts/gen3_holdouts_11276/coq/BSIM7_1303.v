(* BSIM7_1303.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1303) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4269041067440446 ops=292259999 p=12 *)
Lemma bsim_1303_00 : halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1LB1RD_0LA0LG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 292260015). vm_cast_no_check (eq_refl (Some true)). Qed.
