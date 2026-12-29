(* BSIM7_3245.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3245) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55586167192201 ops=28661172 p=12 *)
Lemma bsim_3245_00 : halts (TM_from_str "1RB1LA_1LA0LC_1LF1LD_1RE1LB_0RC0RE_1LA0LG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28661188). vm_cast_no_check (eq_refl (Some true)). Qed.
