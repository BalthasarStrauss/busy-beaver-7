(* BSIM7_11310.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11310) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=212175164496300 ops=46821721 p=8 *)
Lemma bsim_11310_00 : halts (TM_from_str "1RB1RG_0RC1LD_1LA0RF_1LA0LE_0LF1RE_1RA0RD_---0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46821737). vm_cast_no_check (eq_refl (Some true)). Qed.
