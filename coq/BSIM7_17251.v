(* BSIM7_17251.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17251) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8936736314752 ops=23570730 p=12 *)
Lemma bsim_17251_00 : halts (TM_from_str "1RB1LD_1LC0RC_1LA1RD_0RB1RE_0RB0LF_---0LG_1LE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23570746). vm_cast_no_check (eq_refl (Some true)). Qed.
