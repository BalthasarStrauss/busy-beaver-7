(* BSIM7_8575.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8575) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=519505456103 ops=27303474 p=9 *)
Lemma bsim_8575_00 : halts (TM_from_str "1RB0LF_0RC0LF_1RD1LA_1RE0RE_1LA0RG_1RD0LD_0RB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 27303490). vm_cast_no_check (eq_refl (Some true)). Qed.
