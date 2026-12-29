(* BSIM7_12228.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12228) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=180122244978136 ops=39167241 p=12 *)
Lemma bsim_12228_00 : halts (TM_from_str "1RB1RA_1LC0RE_1LA0LD_1LB0LF_0RB1LC_0LG0LA_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39167257). vm_cast_no_check (eq_refl (Some true)). Qed.
