(* BSIM7_17474.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17474) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15368156707922 ops=22382340 p=12 *)
Lemma bsim_17474_00 : halts (TM_from_str "1RB0LE_0RC1RA_1RD0RC_1LA1RB_1LF0RG_0LF0LA_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22382356). vm_cast_no_check (eq_refl (Some true)). Qed.
