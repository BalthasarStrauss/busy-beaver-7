(* BSIM7_16315.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16315) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6015203221192 ops=21295267 p=4 *)
Lemma bsim_16315_00 : halts (TM_from_str "1RB1LG_1LC1RE_0LD1LB_1LA1LB_1RF0RA_0LF0LE_0LE---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 21295283). vm_cast_no_check (eq_refl (Some true)). Qed.
