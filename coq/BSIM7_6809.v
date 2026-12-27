(* BSIM7_6809.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6809) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50543008282370 ops=22855280 p=8 *)
Lemma bsim_6809_00 : halts (TM_from_str "1RB0LA_1LC0RC_1RE0LD_1RA0RG_0LF1RF_1RA0RD_1LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22855296). vm_cast_no_check (eq_refl (Some true)). Qed.
