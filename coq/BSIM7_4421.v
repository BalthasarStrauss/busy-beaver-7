(* BSIM7_4421.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4421) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46423787125 ops=23244279 p=9 *)
Lemma bsim_4421_00 : halts (TM_from_str "1RB1RD_0RC1RE_0LD1RG_0RE1LF_1LA0RA_1LE0LF_---0RB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23244295). vm_cast_no_check (eq_refl (Some true)). Qed.
