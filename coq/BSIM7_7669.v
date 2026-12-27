(* BSIM7_7669.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7669) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=371125804235 ops=27303474 p=9 *)
Lemma bsim_7669_00 : halts (TM_from_str "1RB0RC_0RC1RE_1RD1LC_1RE0LD_1LF0RG_0RC1LA_0RF---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 27303490). vm_cast_no_check (eq_refl (Some true)). Qed.
