(* BSIM7_1171.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1171) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=367652297748 ops=2330380 p=12 *)
Lemma bsim_1171_00 : halts (TM_from_str "1RB1LA_1LA0LC_1LF1LD_1RE1LB_0RC0RE_1LA0LG_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2330396). vm_cast_no_check (eq_refl (Some true)). Qed.
