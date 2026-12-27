(* BSIM7_4673.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4673) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37688456001408 ops=25769737 p=7 *)
Lemma bsim_4673_00 : halts (TM_from_str "1RB1RA_1LC1LE_1RA0LD_0LB1LD_1RF1LF_0LG0RA_---0LA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25769753). vm_cast_no_check (eq_refl (Some true)). Qed.
