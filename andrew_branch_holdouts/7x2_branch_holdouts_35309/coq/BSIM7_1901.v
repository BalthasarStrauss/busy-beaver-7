(* BSIM7_1901.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1901) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1425606642052 ops=7353711 p=9 *)
Lemma bsim_1901_00 : halts (TM_from_str "1RB0LA_0RC1RG_1LD0RF_1RE1RA_0LF1LF_1RD0LE_0RF---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 7353727). vm_cast_no_check (eq_refl (Some true)). Qed.
