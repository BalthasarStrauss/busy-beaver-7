(* BSIM7_6734.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6734) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69459906378 ops=29586264 p=12 *)
Lemma bsim_6734_00 : halts (TM_from_str "1RB1LE_1RC1RE_1LD0LF_---0LA_1RA0RC_0LG0RE_1LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29586280). vm_cast_no_check (eq_refl (Some true)). Qed.
