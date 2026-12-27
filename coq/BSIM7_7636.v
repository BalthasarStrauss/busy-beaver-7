(* BSIM7_7636.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7636) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54188929807 ops=26433871 p=12 *)
Lemma bsim_7636_00 : halts (TM_from_str "1RB1LD_1LC1RB_0LE1RD_0RE0RC_1LF1LG_0RB0LG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26433887). vm_cast_no_check (eq_refl (Some true)). Qed.
