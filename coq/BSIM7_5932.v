(* BSIM7_5932.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5932) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45506107986 ops=22968326 p=12 *)
Lemma bsim_5932_00 : halts (TM_from_str "1RB0LG_0RC1LF_1LB1LD_1RD0RE_1RC1RB_1LA0LC_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22968342). vm_cast_no_check (eq_refl (Some true)). Qed.
