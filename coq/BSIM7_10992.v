(* BSIM7_10992.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10992) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=254158508436117 ops=46496666 p=12 *)
Lemma bsim_10992_00 : halts (TM_from_str "1RB0LD_1RC0RE_1LA1LG_1LC1LA_0RA1RF_0RE1LB_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46496682). vm_cast_no_check (eq_refl (Some true)). Qed.
