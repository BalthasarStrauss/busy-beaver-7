(* BSIM7_15603.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15603) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36598265036 ops=26770692 p=12 *)
Lemma bsim_15603_00 : halts (TM_from_str "1RB1LF_1LC1RE_1LA0LD_1LC1RE_0RD0RC_0LG0LE_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26770708). vm_cast_no_check (eq_refl (Some true)). Qed.
