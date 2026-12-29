(* BSIM7_14941.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14941) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95998004356448 ops=21828963 p=12 *)
Lemma bsim_14941_00 : halts (TM_from_str "1RB1LD_0RC1LE_1RD0LF_0LB0RD_1LB1LG_0LA1LF_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21828979). vm_cast_no_check (eq_refl (Some true)). Qed.
