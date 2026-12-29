(* BSIM7_13573.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13573) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29912968229 ops=21437704 p=12 *)
Lemma bsim_13573_00 : halts (TM_from_str "1RB1LA_1LC0RE_1LF1LD_1RE1LB_1LC0RC_1RF1LG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21437720). vm_cast_no_check (eq_refl (Some true)). Qed.
