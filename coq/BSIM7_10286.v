(* BSIM7_10286.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10286) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113054327547610 ops=43901196 p=12 *)
Lemma bsim_10286_00 : halts (TM_from_str "1RB0LA_0RC0RG_1RD0RC_0RE1RE_1LF1RG_1LG---_1RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43901212). vm_cast_no_check (eq_refl (Some true)). Qed.
