(* BSIM7_3365.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3365) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56953995400533 ops=38577359 p=12 *)
Lemma bsim_3365_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_0LE1LF_1LA0LG_0RE0LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38577375). vm_cast_no_check (eq_refl (Some true)). Qed.
