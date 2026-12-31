(* BSIM7_17703.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17703) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140243418409 ops=20817504 p=6 *)
Lemma bsim_17703_00 : halts (TM_from_str "1RB1RG_0RC0LB_1RD0LA_1RE0RF_1LF1RA_0LA0LF_1LB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 20817520). vm_cast_no_check (eq_refl (Some true)). Qed.
