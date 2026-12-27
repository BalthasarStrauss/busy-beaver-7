(* BSIM7_8634.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8634) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9047838087044 ops=34925850 p=9 *)
Lemma bsim_8634_00 : halts (TM_from_str "1RB1RF_1LC1LB_0LG0LD_1RE0RC_1LA0RD_---0RE_0LA1LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 34925866). vm_cast_no_check (eq_refl (Some true)). Qed.
